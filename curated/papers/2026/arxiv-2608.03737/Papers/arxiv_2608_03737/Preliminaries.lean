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

public import PaperLib.InformationTheory.DifferentialPrivacy.LocalDifferentialPrivacy.Defs
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Preliminaries: Linear-Fractional Monotonicity, Local Differential Privacy, and CPL

This module formalizes the foundational definitions, optimization reductions, asymptotic saturation
limits, and shared $(\alpha, \gamma, \delta)$ sparsity infrastructure from Section 2, Section 4.2.2,
and Appendix B of Sandaru Jayawardana, Sennur Ulukus, Ming Ding, and Kanchana Thilakarathna,
*Dependency Triad: A Metric to Quantify the Dependencies Between Attributes for Local Differential
Privacy* (`arXiv:2608.03737v1`):

1. **Monotonicity of linear-fractional functions**: exact difference identity, derivative formula,
   and monotonic increasing/decreasing criteria for $f(x) = \frac{a_1 x + b_1}{a_2 x + b_2}$
   governed by the determinant $a_1 b_2 - a_2 b_1$.
2. **$\varepsilon$-Local Differential Privacy (LDP) and Correlation-Induced Privacy Leakage (CPL)**:
   Duchi et al.'s $\varepsilon$-LDP predicate `IsLocalDP` built directly on canonical
   `InformationTheory.IsPureLocalDP` (and bridged to `InformationTheory.IsPureDP`), mechanism-level
   CPL `mechanismCPL`, sequential composition total privacy leakage bound
   `totalPrivacyLeakageBound`, subset-based linear-fractional CPL objective `cplObjective`,
   `maxCplObjective`, `pairwiseCPL`, `optimalCPL`, the fundamental vertex reduction
   `mechanismCPL_le_optimalCPL`, and exact attainment `exists_isLocalDP_mechanismCPL_eq_optimalCPL`.
3. **Asymptotic CPL saturation as $\varepsilon \to \infty$**: maximum likelihood ratio bound
   `pairwiseCPL_le_log_maxLikelihoodRatio`, limit `tendsto_pairwiseCPL_atTop`, and matrix saturation
   limit `tendsto_optimalCPL_atTop`.
4. **Sparsity slack vectors and $(\alpha, \gamma, \delta)$ CPL characterization**: sparsity vectors
   `tildeDeltaVec` and `hatDeltaVec`, parameters `sparseAlphaParam`, `sparseGammaParam`, and
   `sparseDeltaParam`, linear ratio-with-slack inequalities
   `le_exp_sparseAlphaParam_mul_add_tildeDeltaVec` and
   `le_exp_sparseGammaParam_mul_add_hatDeltaVec`, piecewise closed-form `alphaGammaDeltaCPL`,
   intersection coordinate `optGPrime`, and the alternative linear-fractional representation
   `alphaGammaDeltaCPL_eq_altRep`.

## Main declarations

- `Papers.arxiv_2608_03737.linearFractionalFn`,
  `Papers.arxiv_2608_03737.linearFractionalFn_sub_linearFractionalFn`,
  `Papers.arxiv_2608_03737.hasDerivAt_linearFractionalFn`,
  `Papers.arxiv_2608_03737.linearFractionalFn_le_of_det_nonneg`,
  `Papers.arxiv_2608_03737.linearFractionalFn_lt_of_det_pos`,
  `Papers.arxiv_2608_03737.linearFractionalFn_le_of_det_nonpos`,
  `Papers.arxiv_2608_03737.linearFractionalFn_lt_of_det_neg`: linear-fractional function,
  algebraic difference formula, derivative, and monotonicity theorems.
- `Papers.arxiv_2608_03737.IsLocalDP`,
  `Papers.arxiv_2608_03737.isLocalDP_iff_isPureDP`,
  `Papers.arxiv_2608_03737.isLocalDP_iff_pointwise`,
  `Papers.arxiv_2608_03737.div_sum_le_exp_of_isLocalDP`: $\varepsilon$-local differential privacy
  on `InformationTheory.IsPureLocalDP` and its subset, pointwise, and ratio characterizations.
- `Papers.arxiv_2608_03737.mechanismCPL`,
  `Papers.arxiv_2608_03737.totalPrivacyLeakageBound`,
  `Papers.arxiv_2608_03737.cplObjective`,
  `Papers.arxiv_2608_03737.cplObjective_eq_linearFractional`,
  `Papers.arxiv_2608_03737.maxCplObjective`,
  `Papers.arxiv_2608_03737.pairwiseCPL`,
  `Papers.arxiv_2608_03737.optimalCPL`,
  `Papers.arxiv_2608_03737.mechanismCPL_le_optimalCPL`,
  `Papers.arxiv_2608_03737.exists_isLocalDP_mechanismCPL_eq_optimalCPL`: mechanism CPL, total
  privacy leakage composition bound, subset optimization objective, and two-sided equivalence
  between mechanism CPL and subset-based optimal CPL.
- `Papers.arxiv_2608_03737.maxLikelihoodRatio`,
  `Papers.arxiv_2608_03737.pairwiseCPL_le_log_maxLikelihoodRatio`,
  `Papers.arxiv_2608_03737.tendsto_pairwiseCPL_atTop`,
  `Papers.arxiv_2608_03737.tendsto_optimalCPL_atTop`: upper bound and $\varepsilon \to \infty$
  saturation limit of CPL.
- `Papers.arxiv_2608_03737.tildeDeltaVec`,
  `Papers.arxiv_2608_03737.hatDeltaVec`,
  `Papers.arxiv_2608_03737.sparseAlphaParam`,
  `Papers.arxiv_2608_03737.sparseGammaParam`,
  `Papers.arxiv_2608_03737.sparseDeltaParam`,
  `Papers.arxiv_2608_03737.le_exp_sparseAlphaParam_mul_add_tildeDeltaVec`,
  `Papers.arxiv_2608_03737.le_exp_sparseGammaParam_mul_add_hatDeltaVec`,
  `Papers.arxiv_2608_03737.alphaGammaDeltaCPL`,
  `Papers.arxiv_2608_03737.optGPrime`,
  `Papers.arxiv_2608_03737.alphaGammaDeltaCPL_eq_altRep`: sparsity parameters, slack constraints,
  piecewise $(\alpha, \gamma, \delta)$ CPL formula, and alternative representation via $g'$.

## Source correspondence

From `arXiv:2608.03737`:

- Appendix B (`main.tex:508-524`), Lemma B.1:
  `linearFractionalFn`, `linearFractionalFn_sub_linearFractionalFn`,
  `hasDerivAt_linearFractionalFn`, `deriv_linearFractionalFn`,
  `linearFractionalFn_le_of_det_nonneg`, `linearFractionalFn_lt_of_det_pos`,
  `linearFractionalFn_le_of_det_nonpos`, `linearFractionalFn_lt_of_det_neg`.
- Section 2.1 (`paper/2-background.tex:12-21`), Definition 2.1:
  `IsLocalDP`, `isLocalDP_def`, `isLocalDP_iff`, `isLocalDP_iff_isPureDP`,
  `isLocalDP_iff_pointwise`, `div_sum_le_exp_of_isLocalDP`.
- Section 2.2 (`paper/2-background.tex:23-92`), Equations (2)–(6):
  `mechanismCPL`, `totalPrivacyLeakageBound`, `cplObjective`, `cplObjective_eq_linearFractional`,
  `cplObjective_pos`, `one_le_max_cplObjective`, `cplObjective_le_exp`, `maxCplObjective`,
  `pairwiseCPL`, `optimalCPL`, `pairwiseCPL_nonneg`, `pairwiseCPL_le_eps`, `optimalCPL_nonneg`,
  `optimalCPL_le_eps`, `mechanismCPL_le_optimalCPL`,
  `exists_isLocalDP_mechanismCPL_eq_optimalCPL`.
- Section 2.2.4 (`paper/2-background.tex:93-102`), Corollary 2.2:
  `maxLikelihoodRatio`, `one_le_maxLikelihoodRatio`, `cplObjective_le_maxLikelihoodRatio`,
  `pairwiseCPL_le_log_maxLikelihoodRatio`, `tendsto_pairwiseCPL_atTop`,
  `optimalCPL_le_log_sup_ratio`, `tendsto_optimalCPL_atTop`.
- Section 4.2.2 (`paper/4-methodology.tex:106-144`) and Appendix E
  (`paper/proof_alpha_beta_delta.tex:277-281`), Equations (9)–(12) and (49):
  `tildeDeltaVec`, `hatDeltaVec`, `sparseAlphaParam`, `sparseGammaParam`, `sparseDeltaParam`,
  `le_exp_sparseAlphaParam_mul_add_tildeDeltaVec`,
  `le_exp_sparseGammaParam_mul_add_hatDeltaVec`, `alphaGammaDeltaCPL`, `optGPrime`,
  `alphaGammaDeltaCPL_eq_altRep`.

## Formalization Notes

None in the results covered by this module.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2608_03737

open Filter ProbabilityTheory InformationTheory
open PaperLib.InformationTheory hiding IsLocalDP isLocalDP_def isLocalDP_iff

/-! ### Appendix B: Monotonicity of Linear-Fractional Functions -/

section LinearFractionalFunctions

/-- A real linear-fractional (Möbius) function
$f(x) = \frac{a_1 x + b_1}{a_2 x + b_2}$. -/
@[expose]
noncomputable def linearFractionalFn (a₁ b₁ a₂ b₂ x : ℝ) : ℝ :=
  (a₁ * x + b₁) / (a₂ * x + b₂)

/-- Function-level unfolding equation for `linearFractionalFn`. -/
lemma linearFractionalFn_def (a₁ b₁ a₂ b₂ : ℝ) :
    linearFractionalFn a₁ b₁ a₂ b₂ = fun x ↦ (a₁ * x + b₁) / (a₂ * x + b₂) := rfl

/-- Pointwise evaluation formula for `linearFractionalFn`. -/
@[simp, grind =]
lemma linearFractionalFn_apply (a₁ b₁ a₂ b₂ x : ℝ) :
    linearFractionalFn a₁ b₁ a₂ b₂ x = (a₁ * x + b₁) / (a₂ * x + b₂) := rfl

/-- Exact algebraic difference identity for a linear-fractional function at two points $x_1, x_2$
with nonvanishing denominators:
$f(x_2) - f(x_1) = \frac{(a_1 b_2 - a_2 b_1)(x_2 - x_1)}{(a_2 x_1 + b_2)(a_2 x_2 + b_2)}$. -/
lemma linearFractionalFn_sub_linearFractionalFn {a₁ b₁ a₂ b₂ x₁ x₂ : ℝ}
    (hx₁ : a₂ * x₁ + b₂ ≠ 0) (hx₂ : a₂ * x₂ + b₂ ≠ 0) :
    linearFractionalFn a₁ b₁ a₂ b₂ x₂ - linearFractionalFn a₁ b₁ a₂ b₂ x₁ =
      (a₁ * b₂ - a₂ * b₁) * (x₂ - x₁) / ((a₂ * x₁ + b₂) * (a₂ * x₂ + b₂)) := by
  simp only [linearFractionalFn_apply]
  rw [div_sub_div _ _ hx₂ hx₁]
  congr 1 <;> ring

/-- Fréchet/Gateaux derivative of $f(x) = \frac{a_1 x + b_1}{a_2 x + b_2}$ at any point $x$ where
$a_2 x + b_2 \ne 0$:
$f'(x) = \frac{a_1 b_2 - a_2 b_1}{(a_2 x + b_2)^2}$. -/
theorem hasDerivAt_linearFractionalFn {a₁ b₁ a₂ b₂ x : ℝ} (hx : a₂ * x + b₂ ≠ 0) :
    HasDerivAt (linearFractionalFn a₁ b₁ a₂ b₂)
      ((a₁ * b₂ - a₂ * b₁) / (a₂ * x + b₂) ^ 2) x := by
  have h₁ : HasDerivAt (fun t : ℝ ↦ a₁ * t + b₁) a₁ x := by
    simpa using ((hasDerivAt_id x).const_mul a₁).add_const b₁
  have h₂ : HasDerivAt (fun t : ℝ ↦ a₂ * t + b₂) a₂ x := by
    simpa using ((hasDerivAt_id x).const_mul a₂).add_const b₂
  have hdiv : HasDerivAt (linearFractionalFn a₁ b₁ a₂ b₂)
      ((a₁ * (a₂ * x + b₂) - (a₁ * x + b₁) * a₂) / (a₂ * x + b₂) ^ 2) x :=
    h₁.div h₂ hx
  convert hdiv using 1
  ring

/-- Value of `deriv (linearFractionalFn a₁ b₁ a₂ b₂) x` when $a_2 x + b_2 \ne 0$. -/
lemma deriv_linearFractionalFn {a₁ b₁ a₂ b₂ x : ℝ} (hx : a₂ * x + b₂ ≠ 0) :
    deriv (linearFractionalFn a₁ b₁ a₂ b₂) x =
      (a₁ * b₂ - a₂ * b₁) / (a₂ * x + b₂) ^ 2 :=
  (hasDerivAt_linearFractionalFn hx).deriv

/-- Non-strict increasing monotonicity of a linear-fractional function on an interval where the
denominator does not change sign and $a_1 b_2 - a_2 b_1 \ge 0$. -/
theorem linearFractionalFn_le_of_det_nonneg {a₁ b₁ a₂ b₂ x₁ x₂ : ℝ}
    (hdet : 0 ≤ a₁ * b₂ - a₂ * b₁)
    (hdenom : 0 < (a₂ * x₁ + b₂) * (a₂ * x₂ + b₂)) (hx : x₁ ≤ x₂) :
    linearFractionalFn a₁ b₁ a₂ b₂ x₁ ≤ linearFractionalFn a₁ b₁ a₂ b₂ x₂ := by
  have hne : (a₂ * x₁ + b₂) * (a₂ * x₂ + b₂) ≠ 0 := hdenom.ne'
  have hx₁ : a₂ * x₁ + b₂ ≠ 0 := left_ne_zero_of_mul hne
  have hx₂ : a₂ * x₂ + b₂ ≠ 0 := right_ne_zero_of_mul hne
  rw [← sub_nonneg, linearFractionalFn_sub_linearFractionalFn hx₁ hx₂]
  exact div_nonneg (mul_nonneg hdet (sub_nonneg.mpr hx)) hdenom.le

/-- Strict increasing monotonicity of a linear-fractional function on an interval where the
denominator does not change sign and $a_1 b_2 - a_2 b_1 > 0$. -/
theorem linearFractionalFn_lt_of_det_pos {a₁ b₁ a₂ b₂ x₁ x₂ : ℝ}
    (hdet : 0 < a₁ * b₂ - a₂ * b₁)
    (hdenom : 0 < (a₂ * x₁ + b₂) * (a₂ * x₂ + b₂)) (hx : x₁ < x₂) :
    linearFractionalFn a₁ b₁ a₂ b₂ x₁ < linearFractionalFn a₁ b₁ a₂ b₂ x₂ := by
  have hne : (a₂ * x₁ + b₂) * (a₂ * x₂ + b₂) ≠ 0 := hdenom.ne'
  have hx₁ : a₂ * x₁ + b₂ ≠ 0 := left_ne_zero_of_mul hne
  have hx₂ : a₂ * x₂ + b₂ ≠ 0 := right_ne_zero_of_mul hne
  rw [← sub_pos, linearFractionalFn_sub_linearFractionalFn hx₁ hx₂]
  exact div_pos (mul_pos hdet (sub_pos.mpr hx)) hdenom

/-- Non-strict decreasing monotonicity of a linear-fractional function on an interval where the
denominator does not change sign and $a_1 b_2 - a_2 b_1 \le 0$. -/
theorem linearFractionalFn_le_of_det_nonpos {a₁ b₁ a₂ b₂ x₁ x₂ : ℝ}
    (hdet : a₁ * b₂ - a₂ * b₁ ≤ 0)
    (hdenom : 0 < (a₂ * x₁ + b₂) * (a₂ * x₂ + b₂)) (hx : x₁ ≤ x₂) :
    linearFractionalFn a₁ b₁ a₂ b₂ x₂ ≤ linearFractionalFn a₁ b₁ a₂ b₂ x₁ := by
  have hne : (a₂ * x₁ + b₂) * (a₂ * x₂ + b₂) ≠ 0 := hdenom.ne'
  have hx₁ : a₂ * x₁ + b₂ ≠ 0 := left_ne_zero_of_mul hne
  have hx₂ : a₂ * x₂ + b₂ ≠ 0 := right_ne_zero_of_mul hne
  rw [← sub_nonpos, linearFractionalFn_sub_linearFractionalFn hx₁ hx₂]
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg hdet (sub_nonneg.mpr hx)) hdenom.le

/-- Strict decreasing monotonicity of a linear-fractional function on an interval where the
denominator does not change sign and $a_1 b_2 - a_2 b_1 < 0$. -/
theorem linearFractionalFn_lt_of_det_neg {a₁ b₁ a₂ b₂ x₁ x₂ : ℝ}
    (hdet : a₁ * b₂ - a₂ * b₁ < 0)
    (hdenom : 0 < (a₂ * x₁ + b₂) * (a₂ * x₂ + b₂)) (hx : x₁ < x₂) :
    linearFractionalFn a₁ b₁ a₂ b₂ x₂ < linearFractionalFn a₁ b₁ a₂ b₂ x₁ := by
  have hne : (a₂ * x₁ + b₂) * (a₂ * x₂ + b₂) ≠ 0 := hdenom.ne'
  have hx₁ : a₂ * x₁ + b₂ ≠ 0 := left_ne_zero_of_mul hne
  have hx₂ : a₂ * x₂ + b₂ ≠ 0 := right_ne_zero_of_mul hne
  rw [← sub_neg, linearFractionalFn_sub_linearFractionalFn hx₁ hx₂]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hdet (sub_pos.mpr hx)) hdenom

end LinearFractionalFunctions

/-! ### Section 2.1: $\varepsilon$-Local Differential Privacy -/

section LocalDifferentialPrivacy

variable {X Y : Type*} [Fintype Y]

/-- A discrete mechanism $Q : X \to Y \to \mathbb{R}$ is $\varepsilon$-locally differentially
private ($\varepsilon$-LDP) if $\varepsilon \ge 0$, $Q$ is a discrete Markov transition kernel, and
$Q$ satisfies canonical $\varepsilon$-pure local differential privacy
`InformationTheory.IsPureLocalDP Q ε`. -/
@[expose]
def IsLocalDP (Q : X → Y → ℝ) (ε : ℝ) : Prop :=
  0 ≤ ε ∧ IsDiscreteMarkovKernel Q ∧ IsPureLocalDP Q ε

/-- Unfolding equation for `IsLocalDP`. -/
lemma isLocalDP_def (Q : X → Y → ℝ) (ε : ℝ) :
    IsLocalDP Q ε = (0 ≤ ε ∧ IsDiscreteMarkovKernel Q ∧ IsPureLocalDP Q ε) := rfl

/-- Defining equivalence for `IsLocalDP` in terms of `InformationTheory.IsPureLocalDP`. -/
@[simp, grind =]
lemma isLocalDP_iff {Q : X → Y → ℝ} {ε : ℝ} :
    IsLocalDP Q ε ↔ 0 ≤ ε ∧ IsDiscreteMarkovKernel Q ∧ IsPureLocalDP Q ε := Iff.rfl

/-- The privacy budget $\varepsilon$ of an $\varepsilon$-LDP mechanism is nonnegative. -/
lemma IsLocalDP.eps_nonneg {Q : X → Y → ℝ} {ε : ℝ} (hQ : IsLocalDP Q ε) : 0 ≤ ε :=
  hQ.1

/-- An $\varepsilon$-LDP mechanism is a discrete Markov kernel. -/
lemma IsLocalDP.isDiscreteMarkovKernel {Q : X → Y → ℝ} {ε : ℝ} (hQ : IsLocalDP Q ε) :
    IsDiscreteMarkovKernel Q :=
  hQ.2.1

/-- An $\varepsilon$-LDP mechanism satisfies canonical `InformationTheory.IsPureLocalDP`. -/
lemma IsLocalDP.isPureLocalDP {Q : X → Y → ℝ} {ε : ℝ} (hQ : IsLocalDP Q ε) :
    IsPureLocalDP Q ε :=
  hQ.2.2

/-- Event probability bound
$\sum_{y \in S} Q(y \mid x) \le e^\varepsilon \sum_{y \in S} Q(y \mid x')$
for an $\varepsilon$-LDP mechanism. -/
lemma IsLocalDP.sum_le {Q : X → Y → ℝ} {ε : ℝ} (hQ : IsLocalDP Q ε)
    (S : Finset Y) (x x' : X) :
    ∑ y ∈ S, Q x y ≤ Real.exp ε * ∑ y ∈ S, Q x' y := by
  simpa [isPureLocalDP_iff, PaperLib.InformationTheory.isLocalDP_iff] using
    hQ.2.2 S (x := x) (x' := x')

/-- Equivalence between `IsLocalDP Q ε` and `InformationTheory.IsPureDP` under the total adjacency
relation `fun _ _ : X ↦ True`. -/
theorem isLocalDP_iff_isPureDP {Q : X → Y → ℝ} {ε : ℝ} :
    IsLocalDP Q ε ↔
      0 ≤ ε ∧ IsDiscreteMarkovKernel Q ∧ IsPureDP (fun _ _ : X ↦ True) Q ε := by
  rw [isLocalDP_iff, isPureLocalDP_iff, isLocalDP_iff_isApproxDP, ← isPureDP_iff]

/-- An $\varepsilon$-LDP mechanism satisfies `IsPureDP` with respect to the total adjacency
relation. -/
lemma IsLocalDP.isPureDP {Q : X → Y → ℝ} {ε : ℝ} (hQ : IsLocalDP Q ε) :
    IsPureDP (fun _ _ : X ↦ True) Q ε :=
  (isLocalDP_iff_isPureDP.mp hQ).2.2

/-- Pointwise characterization of $\varepsilon$-LDP: subset event bounds over all $S \subseteq Y$
are equivalent to singleton bounds $Q(y \mid x) \le e^\varepsilon Q(y \mid x')$ for all
$x, x' \in X$ and $y \in Y$. -/
theorem isLocalDP_iff_pointwise {Q : X → Y → ℝ} {ε : ℝ} :
    IsLocalDP Q ε ↔
      0 ≤ ε ∧ IsDiscreteMarkovKernel Q ∧
        ∀ (x x' : X) (y : Y), Q x y ≤ Real.exp ε * Q x' y := by
  rw [isLocalDP_iff, isPureLocalDP_iff_pointwise]

/-- Pointwise transition bound $Q(y \mid x) \le e^\varepsilon Q(y \mid x')$ for an $\varepsilon$-LDP
mechanism. -/
lemma IsLocalDP.pointwise {Q : X → Y → ℝ} {ε : ℝ} (hQ : IsLocalDP Q ε)
    (x x' : X) (y : Y) :
    Q x y ≤ Real.exp ε * Q x' y :=
  hQ.isPureLocalDP.pointwise x x' y

/-- Ratio form of the $\varepsilon$-LDP condition on any subset $S \subseteq Y$:
$\frac{Q(S \mid x)}{Q(S \mid x')} \le e^\varepsilon$. -/
theorem div_sum_le_exp_of_isLocalDP {Q : X → Y → ℝ} {ε : ℝ} (hQ : IsLocalDP Q ε)
    (S : Finset Y) (x x' : X) :
    (∑ y ∈ S, Q x y) / (∑ y ∈ S, Q x' y) ≤ Real.exp ε := by
  have hnonneg : 0 ≤ ∑ y ∈ S, Q x' y := hQ.isDiscreteMarkovKernel.sum_finset_nonneg x' S
  rcases hnonneg.eq_or_lt with hzero | hpos
  · rw [← hzero, div_zero]
    exact (Real.exp_pos ε).le
  · rw [div_le_iff₀ hpos]
    exact hQ.sum_le S x x'

/-- Pointwise ratio bound $\frac{Q(y \mid x)}{Q(y \mid x')} \le e^\varepsilon$ for an
$\varepsilon$-LDP mechanism. -/
lemma div_le_exp_of_isLocalDP {Q : X → Y → ℝ} {ε : ℝ} (hQ : IsLocalDP Q ε)
    (x x' : X) (y : Y) :
    Q x y / Q x' y ≤ Real.exp ε := by
  simpa using div_sum_le_exp_of_isLocalDP hQ {y} x x'

end LocalDifferentialPrivacy

/-! ### Section 2.2: Direct Privacy Leakage, Mechanism CPL, TPL, and Subset CPL Optimization -/

section PrivacyLeakagesAndCPL

variable {X_k XHat YHat : Type*}

/-- Mechanism-level Correlation-Induced Privacy Leakage (CPL) $L_{\hat{X} \to X_k}$ caused by
releasing the perturbed output $Y \in \hat{\mathcal{Y}}$ of $\hat{X}$ under mechanism
$M : \hat{\mathcal{X}} \to \hat{\mathcal{Y}} \to \mathbb{R}$ when the conditional distribution
$p(\hat{x} \mid X_k = x)$ is $P : \mathcal{X}_k \to \hat{\mathcal{X}} \to \mathbb{R}$:
$L_{\hat{X} \to X_k} = \ln \max_{y \in \hat{\mathcal{Y}},\, x, x' \in \mathcal{X}_k}
\frac{\sum_{u \in \hat{\mathcal{X}}} P(u \mid x) M(y \mid u)}
{\sum_{v \in \hat{\mathcal{X}}} P(v \mid x') M(y \mid v)}$. -/
@[expose]
noncomputable def mechanismCPL [Fintype X_k] [Nonempty X_k] [Fintype XHat]
    [Fintype YHat] [Nonempty YHat] (P : X_k → XHat → ℝ) (M : XHat → YHat → ℝ) : ℝ :=
  Real.log
    ((Finset.univ : Finset (YHat × X_k × X_k)).sup' Finset.univ_nonempty fun p ↦
      compKernel P M p.2.1 p.1 / compKernel P M p.2.2 p.1)

/-- Unfolding formula for `mechanismCPL`. -/
lemma mechanismCPL_def [Fintype X_k] [Nonempty X_k] [Fintype XHat]
    [Fintype YHat] [Nonempty YHat] (P : X_k → XHat → ℝ) (M : XHat → YHat → ℝ) :
    mechanismCPL P M =
      Real.log
        ((Finset.univ : Finset (YHat × X_k × X_k)).sup' Finset.univ_nonempty fun p ↦
          compKernel P M p.2.1 p.1 / compKernel P M p.2.2 p.1) := rfl

/-- Pointwise evaluation formula for `mechanismCPL`. -/
@[simp, grind =]
lemma mechanismCPL_apply [Fintype X_k] [Nonempty X_k] [Fintype XHat]
    [Fintype YHat] [Nonempty YHat] (P : X_k → XHat → ℝ) (M : XHat → YHat → ℝ) :
    mechanismCPL P M =
      Real.log
        ((Finset.univ : Finset (YHat × X_k × X_k)).sup' Finset.univ_nonempty fun p ↦
          compKernel P M p.2.1 p.1 / compKernel P M p.2.2 p.1) := rfl

/-- Sequential-composition Total Privacy Leakage (TPL) upper bound
$\overline{L}_{X_k} = \varepsilon + \sum_{i \in \{1, \dots, n\} \setminus \{k\}} L_{X_i \to X_k}$
for attribute $k$ perturbed with direct privacy budget $\varepsilon$ and pairwise CPL matrix $L$. -/
@[expose]
def totalPrivacyLeakageBound {n : ℕ} (ε : ℝ) (L : Fin n → Fin n → ℝ) (k : Fin n) : ℝ :=
  ε + ∑ i ∈ Finset.univ.erase k, L i k

/-- Unfolding formula for `totalPrivacyLeakageBound`. -/
lemma totalPrivacyLeakageBound_def {n : ℕ} (ε : ℝ) (L : Fin n → Fin n → ℝ) :
    totalPrivacyLeakageBound ε L = fun k ↦ ε + ∑ i ∈ Finset.univ.erase k, L i k := rfl

/-- Pointwise evaluation formula for `totalPrivacyLeakageBound`. -/
@[simp, grind =]
lemma totalPrivacyLeakageBound_apply {n : ℕ} (ε : ℝ) (L : Fin n → Fin n → ℝ) (k : Fin n) :
    totalPrivacyLeakageBound ε L k = ε + ∑ i ∈ Finset.univ.erase k, L i k := rfl

/-- If every pairwise CPL term $L_{i \to k}$ is nonnegative, the total privacy leakage upper bound
is at least the direct privacy leakage budget $\varepsilon$. -/
lemma le_totalPrivacyLeakageBound_of_nonneg {n : ℕ} {ε : ℝ} {L : Fin n → Fin n → ℝ} {k : Fin n}
    (hL : ∀ i ∈ Finset.univ.erase k, 0 ≤ L i k) :
    ε ≤ totalPrivacyLeakageBound ε L k := by
  rw [totalPrivacyLeakageBound_apply, le_add_iff_nonneg_right]
  exact Finset.sum_nonneg hL

/-- Subset-based linear-fractional CPL objective
$F(S, G, G', \varepsilon) =
\frac{\sum_{i \in \hat{\mathcal{X}} \setminus S} G_i + e^\varepsilon \sum_{i \in S} G_i}
{\sum_{i \in \hat{\mathcal{X}} \setminus S} G'_i + e^\varepsilon \sum_{i \in S} G'_i}$. -/
@[expose]
noncomputable def cplObjective [Fintype XHat] (S : Finset XHat)
    (G G' : XHat → ℝ) (ε : ℝ) : ℝ := by
  classical
  exact
    ((∑ i ∈ Finset.univ \ S, G i) + Real.exp ε * ∑ i ∈ S, G i) /
      ((∑ i ∈ Finset.univ \ S, G' i) + Real.exp ε * ∑ i ∈ S, G' i)

/-- Unfolding formula for `cplObjective`. -/
lemma cplObjective_def [Fintype XHat] [DecidableEq XHat] :
    cplObjective (XHat := XHat) = fun S G G' ε ↦
      ((∑ i ∈ Finset.univ \ S, G i) + Real.exp ε * ∑ i ∈ S, G i) /
        ((∑ i ∈ Finset.univ \ S, G' i) + Real.exp ε * ∑ i ∈ S, G' i) := by
  ext S G G' ε
  dsimp [cplObjective]
  congr!

/-- Pointwise evaluation formula for `cplObjective`. -/
@[simp, grind =]
lemma cplObjective_apply [Fintype XHat] [DecidableEq XHat]
    (S : Finset XHat) (G G' : XHat → ℝ) (ε : ℝ) :
    cplObjective S G G' ε =
      ((∑ i ∈ Finset.univ \ S, G i) + Real.exp ε * ∑ i ∈ S, G i) /
        ((∑ i ∈ Finset.univ \ S, G' i) + Real.exp ε * ∑ i ∈ S, G' i) := by
  dsimp [cplObjective]
  congr!

/-- Algebraic identity expressing `cplObjective` in terms of full sums and subset sums over $S$
without requiring decidable equality on $\hat{\mathcal{X}}$. -/
lemma cplObjective_eq_sum_add [Fintype XHat] (S : Finset XHat) (G G' : XHat → ℝ) (ε : ℝ) :
    cplObjective S G G' ε =
      ((∑ i : XHat, G i) + (Real.exp ε - 1) * ∑ i ∈ S, G i) /
        ((∑ i : XHat, G' i) + (Real.exp ε - 1) * ∑ i ∈ S, G' i) := by
  classical
  rw [cplObjective_apply]
  have hG : (∑ i ∈ Finset.univ \ S, G i) + Real.exp ε * ∑ i ∈ S, G i =
      (∑ i : XHat, G i) + (Real.exp ε - 1) * ∑ i ∈ S, G i := by
    have hs := Finset.sum_sdiff (s₁ := S) (s₂ := Finset.univ) (f := G) (Finset.subset_univ S)
    linarith
  have hG' : (∑ i ∈ Finset.univ \ S, G' i) + Real.exp ε * ∑ i ∈ S, G' i =
      (∑ i : XHat, G' i) + (Real.exp ε - 1) * ∑ i ∈ S, G' i := by
    have hs := Finset.sum_sdiff (s₁ := S) (s₂ := Finset.univ) (f := G') (Finset.subset_univ S)
    linarith
  rw [hG, hG']

/-- Linear-fractional reformulation of `cplObjective` for probability distributions $G, G'$:
$F(S, G, G', \varepsilon) =
\frac{1 + (e^\varepsilon - 1) \sum_{i \in S} G_i}{1 + (e^\varepsilon - 1) \sum_{i \in S} G'_i}$. -/
theorem cplObjective_eq_linearFractional [Fintype XHat] {G G' : XHat → ℝ}
    (hG : IsProbDist G) (hG' : IsProbDist G') (S : Finset XHat) (ε : ℝ) :
    cplObjective S G G' ε =
      (1 + (Real.exp ε - 1) * ∑ i ∈ S, G i) /
        (1 + (Real.exp ε - 1) * ∑ i ∈ S, G' i) := by
  rw [cplObjective_eq_sum_add, hG.sum_eq_one, hG'.sum_eq_one]

/-- For a probability distribution $G$ and any subset $S$, the linear combination
$1 + (e^\varepsilon - 1) \sum_{i \in S} G_i$ is strictly positive for every
$\varepsilon \in \mathbb{R}$. -/
lemma one_add_exp_sub_one_mul_sum_pos [Fintype XHat] {G : XHat → ℝ}
    (hG : IsProbDist G) (S : Finset XHat) (ε : ℝ) :
    0 < 1 + (Real.exp ε - 1) * ∑ i ∈ S, G i := by
  have h0 : 0 ≤ ∑ i ∈ S, G i := hG.sum_finset_nonneg S
  have h1 : ∑ i ∈ S, G i ≤ 1 := hG.sum_finset_le_one S
  have hexp : 0 < Real.exp ε := Real.exp_pos ε
  have hcalc : 1 + (Real.exp ε - 1) * ∑ i ∈ S, G i =
      (1 - ∑ i ∈ S, G i) + Real.exp ε * ∑ i ∈ S, G i := by ring
  rw [hcalc]
  rcases h0.eq_or_lt with heq | hpos
  · rw [← heq]
    linarith
  · have hterm1 : 0 ≤ 1 - ∑ i ∈ S, G i := sub_nonneg.mpr h1
    have hterm2 : 0 < Real.exp ε * ∑ i ∈ S, G i := mul_pos hexp hpos
    linarith

/-- For a probability distribution $G$, $\varepsilon \ge 0$, and any subset $S$,
$1 \le 1 + (e^\varepsilon - 1) \sum_{i \in S} G_i$. -/
lemma one_le_one_add_exp_sub_one_mul_sum [Fintype XHat] {G : XHat → ℝ}
    (hG : IsProbDist G) (S : Finset XHat) {ε : ℝ} (hε : 0 ≤ ε) :
    1 ≤ 1 + (Real.exp ε - 1) * ∑ i ∈ S, G i := by
  have h0 : 0 ≤ ∑ i ∈ S, G i := hG.sum_finset_nonneg S
  have hexp : 0 ≤ Real.exp ε - 1 := sub_nonneg.mpr (Real.one_le_exp hε)
  linarith [mul_nonneg hexp h0]

/-- For probability distributions $G, G'$, `cplObjective S G G' ε` is strictly positive for all
$S$ and $\varepsilon$. -/
theorem cplObjective_pos [Fintype XHat] {G G' : XHat → ℝ}
    (hG : IsProbDist G) (hG' : IsProbDist G') (S : Finset XHat) (ε : ℝ) :
    0 < cplObjective S G G' ε := by
  rw [cplObjective_eq_linearFractional hG hG']
  exact div_pos (one_add_exp_sub_one_mul_sum_pos hG S ε)
    (one_add_exp_sub_one_mul_sum_pos hG' S ε)

/-- At $S = \emptyset$, `cplObjective ∅ G G' ε = 1` for any probability distributions $G, G'$. -/
lemma cplObjective_empty [Fintype XHat] {G G' : XHat → ℝ}
    (hG : IsProbDist G) (hG' : IsProbDist G') (ε : ℝ) :
    cplObjective ∅ G G' ε = 1 := by
  rw [cplObjective_eq_linearFractional hG hG']
  simp

/-- At $S = \mathrm{univ}$, `cplObjective Finset.univ G G' ε = 1` for any probability distributions
$G, G'$. -/
lemma cplObjective_univ [Fintype XHat] {G G' : XHat → ℝ}
    (hG : IsProbDist G) (hG' : IsProbDist G') (ε : ℝ) :
    cplObjective Finset.univ G G' ε = 1 := by
  rw [cplObjective_eq_linearFractional hG hG', hG.sum_eq_one, hG'.sum_eq_one]
  have hpos : 0 < 1 + (Real.exp ε - 1) * 1 := by
    simpa using Real.exp_pos ε
  exact div_self hpos.ne'

/-- For probability distributions $G, G'$ and $\varepsilon \ge 0$,
`cplObjective S G G' ε ≤ Real.exp ε` for every subset $S \subseteq \hat{\mathcal{X}}$. -/
theorem cplObjective_le_exp [Fintype XHat] {G G' : XHat → ℝ}
    (hG : IsProbDist G) (hG' : IsProbDist G') (S : Finset XHat) {ε : ℝ} (hε : 0 ≤ ε) :
    cplObjective S G G' ε ≤ Real.exp ε := by
  rw [cplObjective_eq_linearFractional hG hG']
  have hden_ge : 1 ≤ 1 + (Real.exp ε - 1) * ∑ i ∈ S, G' i :=
    one_le_one_add_exp_sub_one_mul_sum hG' S hε
  have hden_pos : 0 < 1 + (Real.exp ε - 1) * ∑ i ∈ S, G' i := by linarith
  rw [div_le_iff₀ hden_pos]
  have hG_le : ∑ i ∈ S, G i ≤ 1 := hG.sum_finset_le_one S
  have hexp_ge : 0 ≤ Real.exp ε - 1 := sub_nonneg.mpr (Real.one_le_exp hε)
  have hnum_le : 1 + (Real.exp ε - 1) * ∑ i ∈ S, G i ≤ Real.exp ε := by
    calc
      1 + (Real.exp ε - 1) * ∑ i ∈ S, G i ≤ 1 + (Real.exp ε - 1) * 1 := by
        linarith [mul_le_mul_of_nonneg_left hG_le hexp_ge]
      _ = Real.exp ε := by ring
  calc
    1 + (Real.exp ε - 1) * ∑ i ∈ S, G i ≤ Real.exp ε * 1 := by linarith
    _ ≤ Real.exp ε * (1 + (Real.exp ε - 1) * ∑ i ∈ S, G' i) :=
      mul_le_mul_of_nonneg_left hden_ge (Real.exp_pos ε).le

/-- Maximum of the linear-fractional CPL objective $F(S, G, G', \varepsilon)$ over all subsets
$S \subseteq \hat{\mathcal{X}}$. -/
@[expose]
noncomputable def maxCplObjective [Fintype XHat] (G G' : XHat → ℝ) (ε : ℝ) : ℝ :=
  (Finset.univ : Finset (Finset XHat)).sup' Finset.univ_nonempty
    (fun S ↦ cplObjective S G G' ε)

/-- Unfolding formula for `maxCplObjective`. -/
lemma maxCplObjective_def [Fintype XHat] (G G' : XHat → ℝ) (ε : ℝ) :
    maxCplObjective G G' ε =
      (Finset.univ : Finset (Finset XHat)).sup' Finset.univ_nonempty
        (fun S ↦ cplObjective S G G' ε) := rfl

/-- Pointwise evaluation formula for `maxCplObjective`. -/
@[simp, grind =]
lemma maxCplObjective_apply [Fintype XHat] (G G' : XHat → ℝ) (ε : ℝ) :
    maxCplObjective G G' ε =
      (Finset.univ : Finset (Finset XHat)).sup' Finset.univ_nonempty
        (fun S ↦ cplObjective S G G' ε) := rfl

/-- Every subset $S \subseteq \hat{\mathcal{X}}$ has objective value bounded by
`maxCplObjective G G' ε`. -/
lemma le_maxCplObjective [Fintype XHat] (S : Finset XHat) (G G' : XHat → ℝ) (ε : ℝ) :
    cplObjective S G G' ε ≤ maxCplObjective G G' ε :=
  Finset.le_sup' (f := fun T ↦ cplObjective T G G' ε) (Finset.mem_univ S)

/-- For probability distributions $G, G'$, `1 ≤ maxCplObjective G G' ε` (achieved at $S = \emptyset$
and $S = \mathrm{univ}$). -/
theorem one_le_max_cplObjective [Fintype XHat] {G G' : XHat → ℝ}
    (hG : IsProbDist G) (hG' : IsProbDist G') (ε : ℝ) :
    1 ≤ maxCplObjective G G' ε := by
  calc
    (1 : ℝ) = cplObjective ∅ G G' ε := (cplObjective_empty hG hG' ε).symm
    _ ≤ maxCplObjective G G' ε := le_maxCplObjective ∅ G G' ε

/-- For probability distributions $G, G'$, `0 < maxCplObjective G G' ε`. -/
lemma maxCplObjective_pos [Fintype XHat] {G G' : XHat → ℝ}
    (hG : IsProbDist G) (hG' : IsProbDist G') (ε : ℝ) :
    0 < maxCplObjective G G' ε :=
  lt_of_lt_of_le zero_lt_one (one_le_max_cplObjective hG hG' ε)

/-- For probability distributions $G, G'$ and $\varepsilon \ge 0$,
`maxCplObjective G G' ε ≤ Real.exp ε`. -/
lemma maxCplObjective_le_exp [Fintype XHat] {G G' : XHat → ℝ}
    (hG : IsProbDist G) (hG' : IsProbDist G') {ε : ℝ} (hε : 0 ≤ ε) :
    maxCplObjective G G' ε ≤ Real.exp ε :=
  Finset.sup'_le Finset.univ_nonempty _ fun S _ ↦ cplObjective_le_exp hG hG' S hε

/-- Pairwise optimal CPL
$\mathrm{CPL}^\star(G, G', \varepsilon) = \ln \max_{S \subseteq \hat{\mathcal{X}}}
F(S, G, G', \varepsilon)$ for a fixed pair of conditional probability vectors $(G, G')$. -/
@[expose]
noncomputable def pairwiseCPL [Fintype XHat] (G G' : XHat → ℝ) (ε : ℝ) : ℝ :=
  Real.log (maxCplObjective G G' ε)

/-- Unfolding formula for `pairwiseCPL`. -/
lemma pairwiseCPL_def [Fintype XHat] (G G' : XHat → ℝ) (ε : ℝ) :
    pairwiseCPL G G' ε = Real.log (maxCplObjective G G' ε) := rfl

/-- Pointwise evaluation formula for `pairwiseCPL`. -/
@[simp, grind =]
lemma pairwiseCPL_apply [Fintype XHat] (G G' : XHat → ℝ) (ε : ℝ) :
    pairwiseCPL G G' ε = Real.log (maxCplObjective G G' ε) := rfl

/-- Optimal Correlation-Induced Privacy Leakage $\mathrm{CPL}^\star(P, \varepsilon) =
\max_{x, x' \in \mathcal{X}_k} \mathrm{CPL}^\star(P(\cdot \mid x), P(\cdot \mid x'), \varepsilon)$
across all realizations of attribute $X_k$. -/
@[expose]
noncomputable def optimalCPL [Fintype X_k] [Nonempty X_k] [Fintype XHat]
    (P : X_k → XHat → ℝ) (ε : ℝ) : ℝ :=
  (Finset.univ : Finset (X_k × X_k)).sup' Finset.univ_nonempty
    (fun p ↦ pairwiseCPL (P p.1) (P p.2) ε)

/-- Unfolding formula for `optimalCPL`. -/
lemma optimalCPL_def [Fintype X_k] [Nonempty X_k] [Fintype XHat]
    (P : X_k → XHat → ℝ) (ε : ℝ) :
    optimalCPL P ε =
      (Finset.univ : Finset (X_k × X_k)).sup' Finset.univ_nonempty
        (fun p ↦ pairwiseCPL (P p.1) (P p.2) ε) := rfl

/-- Pointwise evaluation formula for `optimalCPL`. -/
@[simp, grind =]
lemma optimalCPL_apply [Fintype X_k] [Nonempty X_k] [Fintype XHat]
    (P : X_k → XHat → ℝ) (ε : ℝ) :
    optimalCPL P ε =
      (Finset.univ : Finset (X_k × X_k)).sup' Finset.univ_nonempty
        (fun p ↦ pairwiseCPL (P p.1) (P p.2) ε) := rfl

/-- For any pair $(x, x') \in \mathcal{X}_k \times \mathcal{X}_k$,
`pairwiseCPL (P x) (P x') ε ≤ optimalCPL P ε`. -/
lemma pairwiseCPL_le_optimalCPL [Fintype X_k] [Nonempty X_k] [Fintype XHat]
    (P : X_k → XHat → ℝ) (x x' : X_k) (ε : ℝ) :
    pairwiseCPL (P x) (P x') ε ≤ optimalCPL P ε :=
  Finset.le_sup' (f := fun p : X_k × X_k ↦ pairwiseCPL (P p.1) (P p.2) ε)
    (Finset.mem_univ (x, x'))

/-- For probability distributions $G, G'$, `0 ≤ pairwiseCPL G G' ε`. -/
theorem pairwiseCPL_nonneg [Fintype XHat] {G G' : XHat → ℝ}
    (hG : IsProbDist G) (hG' : IsProbDist G') (ε : ℝ) :
    0 ≤ pairwiseCPL G G' ε :=
  Real.log_nonneg (one_le_max_cplObjective hG hG' ε)

/-- For probability distributions $G, G'$ and $\varepsilon \ge 0$, `pairwiseCPL G G' ε ≤ ε`. -/
theorem pairwiseCPL_le_eps [Fintype XHat] {G G' : XHat → ℝ}
    (hG : IsProbDist G) (hG' : IsProbDist G') {ε : ℝ} (hε : 0 ≤ ε) :
    pairwiseCPL G G' ε ≤ ε := by
  calc
    pairwiseCPL G G' ε = Real.log (maxCplObjective G G' ε) := rfl
    _ ≤ Real.log (Real.exp ε) :=
      Real.log_le_log (maxCplObjective_pos hG hG' ε) (maxCplObjective_le_exp hG hG' hε)
    _ = ε := Real.log_exp ε

/-- For a discrete Markov kernel $P$, `0 ≤ optimalCPL P ε`. -/
theorem optimalCPL_nonneg [Fintype X_k] [Nonempty X_k] [Fintype XHat]
    {P : X_k → XHat → ℝ} (hP : IsDiscreteMarkovKernel P) (ε : ℝ) :
    0 ≤ optimalCPL P ε := by
  obtain ⟨x₀⟩ := ‹Nonempty X_k›
  exact le_trans (pairwiseCPL_nonneg (hP x₀) (hP x₀) ε) (pairwiseCPL_le_optimalCPL P x₀ x₀ ε)

/-- For a discrete Markov kernel $P$ and $\varepsilon \ge 0$, `optimalCPL P ε ≤ ε`. -/
theorem optimalCPL_le_eps [Fintype X_k] [Nonempty X_k] [Fintype XHat]
    {P : X_k → XHat → ℝ} (hP : IsDiscreteMarkovKernel P) {ε : ℝ} (hε : 0 ≤ ε) :
    optimalCPL P ε ≤ ε :=
  Finset.sup'_le Finset.univ_nonempty _ fun p _ ↦ pairwiseCPL_le_eps (hP p.1) (hP p.2) hε

/-- Vertex bound for linear-fractional maximization over the $\varepsilon$-LDP ratio box:
if $G, G'$ are probability distributions on $\hat{\mathcal{X}}$ and
$C : \hat{\mathcal{X}} \to \mathbb{R}$ satisfies $0 \le C_u$ and $C_u \le e^\varepsilon C_v$ for all
$u, v \in \hat{\mathcal{X}}$, then
$\sum_u G_u C_u \le \mathrm{maxCplObjective}(G, G', \varepsilon) \sum_u G'_u C_u$. -/
theorem sum_mul_le_maxCplObjective_mul_sum [Fintype XHat] {G G' C : XHat → ℝ} {ε : ℝ}
    (hG : IsProbDist G) (hG' : IsProbDist G')
    (hC_nonneg : ∀ u, 0 ≤ C u) (hC_ratio : ∀ u v, C u ≤ Real.exp ε * C v) :
    ∑ u : XHat, G u * C u ≤ maxCplObjective G G' ε * ∑ u : XHat, G' u * C u := by
  classical
  have hne : (Finset.univ : Finset XHat).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h1 := hG.sum_eq_one
    rw [hemp, Finset.sum_empty] at h1
    norm_num at h1
  obtain ⟨v₀, _, hv₀⟩ := Finset.exists_mem_eq_inf' hne C
  let m : ℝ := Finset.univ.inf' hne C
  have hm_nonneg : 0 ≤ m := by
    change 0 ≤ Finset.univ.inf' hne C
    rw [hv₀]
    exact hC_nonneg v₀
  have hm_le : ∀ u : XHat, m ≤ C u := fun u ↦ Finset.inf'_le C (Finset.mem_univ u)
  have hC_le : ∀ u : XHat, C u ≤ Real.exp ε * m := fun u ↦ by
    change C u ≤ Real.exp ε * Finset.univ.inf' hne C
    rw [hv₀]
    exact hC_ratio u v₀
  let L : ℝ := maxCplObjective G G' ε
  let S : Finset XHat := Finset.univ.filter fun u ↦ 0 ≤ G u - L * G' u
  have hpoint : ∀ u : XHat,
      C u * (G u - L * G' u) ≤
        m * (if u ∈ S then Real.exp ε * (G u - L * G' u) else G u - L * G' u) := by
    intro u
    by_cases hu : u ∈ S
    · simp only [hu, ↓reduceIte]
      have hdiff : 0 ≤ G u - L * G' u := (Finset.mem_filter.mp hu).2
      calc
        C u * (G u - L * G' u) ≤ (Real.exp ε * m) * (G u - L * G' u) :=
          mul_le_mul_of_nonneg_right (hC_le u) hdiff
        _ = m * (Real.exp ε * (G u - L * G' u)) := by ring
    · simp only [hu, ↓reduceIte]
      have hdiff : G u - L * G' u ≤ 0 := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hu
        exact hu.le
      exact mul_le_mul_of_nonpos_right (hm_le u) hdiff
  have hsum_le : ∑ u : XHat, C u * (G u - L * G' u) ≤
      m * ((∑ u ∈ Finset.univ \ S, (G u - L * G' u)) +
        Real.exp ε * ∑ u ∈ S, (G u - L * G' u)) := by
    calc
      ∑ u : XHat, C u * (G u - L * G' u) ≤
          ∑ u : XHat, m * (if u ∈ S then Real.exp ε * (G u - L * G' u) else G u - L * G' u) :=
        Finset.sum_le_sum fun u _ ↦ hpoint u
      _ = m * ∑ u : XHat,
          (if u ∈ S then Real.exp ε * (G u - L * G' u) else G u - L * G' u) :=
        (Finset.mul_sum _ _ m).symm
      _ = m * ((∑ u ∈ Finset.univ \ S, (G u - L * G' u)) +
          Real.exp ε * ∑ u ∈ S, (G u - L * G' u)) := by
        congr 1
        rw [← Finset.sum_sdiff (Finset.subset_univ S), Finset.mul_sum]
        have h₁ : ∑ u ∈ Finset.univ \ S,
            (if u ∈ S then Real.exp ε * (G u - L * G' u) else G u - L * G' u) =
            ∑ u ∈ Finset.univ \ S, (G u - L * G' u) := by
          refine Finset.sum_congr rfl fun u hu ↦ ?_
          have huS : u ∉ S := (Finset.mem_sdiff.mp hu).2
          simp only [huS, ↓reduceIte]
        have h₂ : ∑ u ∈ S,
            (if u ∈ S then Real.exp ε * (G u - L * G' u) else G u - L * G' u) =
            ∑ u ∈ S, Real.exp ε * (G u - L * G' u) := by
          refine Finset.sum_congr rfl fun u hu ↦ ?_
          simp only [hu, ↓reduceIte]
        rw [h₁, h₂]
  have hS_le : cplObjective S G G' ε ≤ L := le_maxCplObjective S G G' ε
  have hden_pos : 0 < (∑ u ∈ Finset.univ \ S, G' u) + Real.exp ε * ∑ u ∈ S, G' u := by
    have hcalc : (∑ u ∈ Finset.univ \ S, G' u) + Real.exp ε * ∑ u ∈ S, G' u =
        1 + (Real.exp ε - 1) * ∑ u ∈ S, G' u := by
      have hs := Finset.sum_sdiff (s₁ := S) (s₂ := Finset.univ) (f := G') (Finset.subset_univ S)
      have h1 := hG'.sum_eq_one
      linarith
    rw [hcalc]
    exact one_add_exp_sub_one_mul_sum_pos hG' S ε
  rw [cplObjective_apply, div_le_iff₀ hden_pos] at hS_le
  have hinner_nonpos :
      (∑ u ∈ Finset.univ \ S, (G u - L * G' u)) +
        Real.exp ε * ∑ u ∈ S, (G u - L * G' u) ≤ 0 := by
    have hsplit₁ : ∑ u ∈ Finset.univ \ S, (G u - L * G' u) =
        (∑ u ∈ Finset.univ \ S, G u) - L * ∑ u ∈ Finset.univ \ S, G' u := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hsplit₂ : ∑ u ∈ S, (G u - L * G' u) =
        (∑ u ∈ S, G u) - L * ∑ u ∈ S, G' u := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hsplit₁, hsplit₂]
    linarith
  have hprod_nonpos :
      m * ((∑ u ∈ Finset.univ \ S, (G u - L * G' u)) +
        Real.exp ε * ∑ u ∈ S, (G u - L * G' u)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hm_nonneg hinner_nonpos
  have htot : ∑ u : XHat, C u * (G u - L * G' u) ≤ 0 := le_trans hsum_le hprod_nonpos
  have htot_eq : ∑ u : XHat, C u * (G u - L * G' u) =
      (∑ u : XHat, G u * C u) - L * ∑ u : XHat, G' u * C u := by
    calc
      ∑ u : XHat, C u * (G u - L * G' u) =
          ∑ u : XHat, (G u * C u - L * (G' u * C u)) :=
        Finset.sum_congr rfl fun u _ ↦ by ring
      _ = (∑ u : XHat, G u * C u) - L * ∑ u : XHat, G' u * C u := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  linarith

/-- Fundamental LDP reduction: for any conditional distribution kernel $P$ and any $\varepsilon$-LDP
mechanism $M$ on $\hat{\mathcal{X}}$ with positive marginal output probabilities, the mechanism CPL
is bounded above by the subset-based optimal CPL $\mathrm{CPL}^\star(P, \varepsilon)$. -/
theorem mechanismCPL_le_optimalCPL [Fintype X_k] [Nonempty X_k] [Fintype XHat]
    [Fintype YHat] [Nonempty YHat] {P : X_k → XHat → ℝ} {M : XHat → YHat → ℝ} {ε : ℝ}
    (hP : IsDiscreteMarkovKernel P) (hM : IsLocalDP M ε)
    (hpos : ∀ x' y, 0 < compKernel P M x' y) :
    mechanismCPL P M ≤ optimalCPL P ε := by
  rw [mechanismCPL_apply]
  obtain ⟨y₀⟩ := ‹Nonempty YHat›
  obtain ⟨x₀⟩ := ‹Nonempty X_k›
  have hsup_pos : 0 < (Finset.univ : Finset (YHat × X_k × X_k)).sup' Finset.univ_nonempty
      (fun p ↦ compKernel P M p.2.1 p.1 / compKernel P M p.2.2 p.1) := by
    have h0 : 0 < compKernel P M x₀ y₀ / compKernel P M x₀ y₀ :=
      div_pos (hpos x₀ y₀) (hpos x₀ y₀)
    exact lt_of_lt_of_le h0
      (Finset.le_sup' (f := fun p : YHat × X_k × X_k ↦
        compKernel P M p.2.1 p.1 / compKernel P M p.2.2 p.1)
        (Finset.mem_univ (y₀, x₀, x₀)))
  rw [← Real.log_exp (optimalCPL P ε)]
  refine Real.log_le_log hsup_pos ?_
  refine Finset.sup'_le Finset.univ_nonempty _ fun p _ ↦ ?_
  rcases p with ⟨y, x, x'⟩
  have hratio_le : compKernel P M x y / compKernel P M x' y ≤
      maxCplObjective (P x) (P x') ε := by
    rw [div_le_iff₀ (hpos x' y)]
    simpa [compKernel_apply] using
      sum_mul_le_maxCplObjective_mul_sum (hP x) (hP x')
        (fun u ↦ hM.isDiscreteMarkovKernel.nonneg u y)
        (fun u v ↦ hM.pointwise u v y)
  calc
    compKernel P M x y / compKernel P M x' y ≤ maxCplObjective (P x) (P x') ε := hratio_le
    _ = Real.exp (pairwiseCPL (P x) (P x') ε) :=
      (Real.exp_log (maxCplObjective_pos (hP x) (hP x') ε)).symm
    _ ≤ Real.exp (optimalCPL P ε) :=
      Real.exp_le_exp.mpr (pairwiseCPL_le_optimalCPL P x x' ε)

/-- Exact attainment of `optimalCPL P ε` by an $\varepsilon$-LDP mechanism (Section 2.2.4,
Equations (4)–(6)): for any discrete Markov kernel $P$ and privacy budget $\varepsilon \ge 0$,
there exists a binary randomized-response $\varepsilon$-LDP mechanism
$M : \hat{\mathcal{X}} \to \mathrm{Bool} \to \mathbb{R}$ with strictly positive marginal output
probabilities attaining `mechanismCPL P M = optimalCPL P ε`. -/
theorem exists_isLocalDP_mechanismCPL_eq_optimalCPL [Fintype X_k] [Nonempty X_k]
    [Fintype XHat] {P : X_k → XHat → ℝ} {ε : ℝ}
    (hP : IsDiscreteMarkovKernel P) (hε : 0 ≤ ε) :
    ∃ M : XHat → Bool → ℝ,
      IsLocalDP M ε ∧ (∀ x y, 0 < compKernel P M x y) ∧ mechanismCPL P M = optimalCPL P ε := by
  classical
  obtain ⟨⟨x₀, x₀'⟩, _, hpair⟩ :=
    Finset.exists_mem_eq_sup' (s := (Finset.univ : Finset (X_k × X_k))) Finset.univ_nonempty
      (fun p ↦ pairwiseCPL (P p.1) (P p.2) ε)
  obtain ⟨S₀, _, hS₀⟩ :=
    Finset.exists_mem_eq_sup' (s := (Finset.univ : Finset (Finset XHat))) Finset.univ_nonempty
      (fun S ↦ cplObjective S (P x₀) (P x₀') ε)
  let c : ℝ := 1 / (Real.exp ε + 1)
  have hc_pos : 0 < c := div_pos zero_lt_one (add_pos (Real.exp_pos ε) zero_lt_one)
  let M : XHat → Bool → ℝ := fun u y ↦
    match y with
    | true => if u ∈ S₀ then Real.exp ε * c else c
    | false => if u ∈ S₀ then c else Real.exp ε * c
  have hexp_ge : 1 ≤ Real.exp ε := Real.one_le_exp hε
  have hM_pos : ∀ u y, 0 < M u y := fun u y ↦ by
    cases y <;> dsimp only [M] <;> split_ifs <;>
      first | exact mul_pos (Real.exp_pos ε) hc_pos | exact hc_pos
  have hM_kernel : IsDiscreteMarkovKernel M := by
    rw [isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
    refine ⟨fun u y ↦ (hM_pos u y).le, fun u ↦ ?_⟩
    simp only [Fintype.sum_bool, M]
    split_ifs <;> dsimp only [c]
    · field_simp [(add_pos (Real.exp_pos ε) zero_lt_one).ne']
    · field_simp [(add_pos (Real.exp_pos ε) zero_lt_one).ne']
      ring
  have hM_ldp : IsLocalDP M ε := by
    rw [isLocalDP_iff_pointwise]
    have hlow : ∀ u y, c ≤ M u y := fun u y ↦ by
      cases y <;> dsimp only [M] <;> split_ifs <;>
        first | exact le_rfl | exact le_mul_of_one_le_left hc_pos.le hexp_ge
    have hhigh : ∀ u y, M u y ≤ Real.exp ε * c := fun u y ↦ by
      cases y <;> dsimp only [M] <;> split_ifs <;>
        first | exact le_rfl | exact le_mul_of_one_le_left hc_pos.le hexp_ge
    refine ⟨hε, hM_kernel, fun u u' y ↦ ?_⟩
    exact le_trans (hhigh u y) (mul_le_mul_of_nonneg_left (hlow u' y) (Real.exp_pos ε).le)
  have hcomp_pos : ∀ x y, 0 < compKernel P M x y := fun x y ↦ by
    rw [compKernel_apply]
    have hlow : ∀ u : XHat, c * P x u ≤ P x u * M u y := fun u ↦ by
      have hMu : c ≤ M u y := by
        cases y <;> dsimp only [M] <;> split_ifs <;>
          first | exact le_rfl | exact le_mul_of_one_le_left hc_pos.le hexp_ge
      nlinarith [(hP x).nonneg u]
    have hsum : c ≤ ∑ u : XHat, P x u * M u y := by
      calc
        c = c * ∑ u : XHat, P x u := by rw [(hP x).sum_eq_one, mul_one]
        _ = ∑ u : XHat, c * P x u := Finset.mul_sum Finset.univ (fun u ↦ P x u) c
        _ ≤ ∑ u : XHat, P x u * M u y := Finset.sum_le_sum fun u _ ↦ hlow u
    exact lt_of_lt_of_le hc_pos hsum
  have hcomp_true : ∀ x : X_k,
      compKernel P M x true =
        c * ((∑ u ∈ Finset.univ \ S₀, P x u) + Real.exp ε * ∑ u ∈ S₀, P x u) := fun x ↦ by
    rw [compKernel_apply, ← Finset.sum_sdiff (Finset.subset_univ S₀)]
    have h1 : ∑ u ∈ Finset.univ \ S₀, P x u * M u true = c * ∑ u ∈ Finset.univ \ S₀, P x u := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      have hu' : u ∉ S₀ := (Finset.mem_sdiff.mp hu).2
      simp only [M, hu', ↓reduceIte]
      ring
    have h2 : ∑ u ∈ S₀, P x u * M u true = c * (Real.exp ε * ∑ u ∈ S₀, P x u) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      simp only [M, hu, ↓reduceIte]
      ring
    rw [h1, h2, mul_add]
  have hratio_eq :
      compKernel P M x₀ true / compKernel P M x₀' true = cplObjective S₀ (P x₀) (P x₀') ε := by
    rw [hcomp_true x₀, hcomp_true x₀', mul_div_mul_left _ _ hc_pos.ne', cplObjective_apply]
  refine ⟨M, hM_ldp, hcomp_pos, le_antisymm (mechanismCPL_le_optimalCPL hP hM_ldp hcomp_pos) ?_⟩
  rw [optimalCPL_apply, hpair, pairwiseCPL_apply, maxCplObjective_apply, hS₀, ← hratio_eq,
    mechanismCPL_apply]
  exact Real.log_le_log (div_pos (hcomp_pos x₀ true) (hcomp_pos x₀' true))
    (Finset.le_sup' (f := fun p : Bool × X_k × X_k ↦
      compKernel P M p.2.1 p.1 / compKernel P M p.2.2 p.1) (Finset.mem_univ (true, x₀, x₀')))

end PrivacyLeakagesAndCPL

/-! ### Section 2.2.4: Asymptotic Saturation of CPL as $\varepsilon \to \infty$ -/

section AsymptoticSaturation

variable {X_k XHat : Type*}

/-- Maximum pointwise likelihood ratio $\max_{i \in \hat{\mathcal{X}}} \frac{G_i}{G'_i}$ between two
probability distributions $G, G'$ on a nonempty finite alphabet $\hat{\mathcal{X}}$. -/
@[expose]
noncomputable def maxLikelihoodRatio [Fintype XHat] [Nonempty XHat]
    (G G' : XHat → ℝ) : ℝ :=
  (Finset.univ : Finset XHat).sup' Finset.univ_nonempty (fun i ↦ G i / G' i)

/-- Unfolding formula for `maxLikelihoodRatio`. -/
lemma maxLikelihoodRatio_def [Fintype XHat] [Nonempty XHat] (G G' : XHat → ℝ) :
    maxLikelihoodRatio G G' =
      (Finset.univ : Finset XHat).sup' Finset.univ_nonempty (fun i ↦ G i / G' i) := rfl

/-- Pointwise evaluation formula for `maxLikelihoodRatio`. -/
@[simp, grind =]
lemma maxLikelihoodRatio_apply [Fintype XHat] [Nonempty XHat] (G G' : XHat → ℝ) :
    maxLikelihoodRatio G G' =
      (Finset.univ : Finset XHat).sup' Finset.univ_nonempty (fun i ↦ G i / G' i) := rfl

/-- Each coordinate ratio $G_i / G'_i$ is bounded above by `maxLikelihoodRatio G G'`. -/
lemma div_le_maxLikelihoodRatio [Fintype XHat] [Nonempty XHat]
    (G G' : XHat → ℝ) (i : XHat) :
    G i / G' i ≤ maxLikelihoodRatio G G' :=
  Finset.le_sup' (f := fun j ↦ G j / G' j) (Finset.mem_univ i)

/-- For probability distributions $G, G'$ with $G'_i > 0$ for all $i$,
`1 ≤ maxLikelihoodRatio G G'`. -/
theorem one_le_maxLikelihoodRatio [Fintype XHat] [Nonempty XHat] {G G' : XHat → ℝ}
    (hG : IsProbDist G) (hG' : IsProbDist G') (hG'_pos : ∀ i, 0 < G' i) :
    1 ≤ maxLikelihoodRatio G G' := by
  have hle : ∀ i : XHat, G i ≤ maxLikelihoodRatio G G' * G' i := fun i ↦ by
    exact (div_le_iff₀ (hG'_pos i)).mp (div_le_maxLikelihoodRatio G G' i)
  calc
    (1 : ℝ) = ∑ i : XHat, G i := hG.sum_eq_one.symm
    _ ≤ ∑ i : XHat, maxLikelihoodRatio G G' * G' i := Finset.sum_le_sum fun i _ ↦ hle i
    _ = maxLikelihoodRatio G G' * ∑ i : XHat, G' i :=
      (Finset.mul_sum _ _ (maxLikelihoodRatio G G')).symm
    _ = maxLikelihoodRatio G G' := by rw [hG'.sum_eq_one, mul_one]

/-- For probability distributions $G, G'$ with $G'_i > 0$ and $\varepsilon \ge 0$, every subset
objective `cplObjective S G G' ε` is bounded above by `maxLikelihoodRatio G G'`. -/
theorem cplObjective_le_maxLikelihoodRatio [Fintype XHat] [Nonempty XHat] {G G' : XHat → ℝ}
    (hG : IsProbDist G) (hG' : IsProbDist G') (hG'_pos : ∀ i, 0 < G' i)
    (S : Finset XHat) {ε : ℝ} (hε : 0 ≤ ε) :
    cplObjective S G G' ε ≤ maxLikelihoodRatio G G' := by
  rw [cplObjective_eq_linearFractional hG hG']
  have hden_pos : 0 < 1 + (Real.exp ε - 1) * ∑ i ∈ S, G' i :=
    one_add_exp_sub_one_mul_sum_pos hG' S ε
  rw [div_le_iff₀ hden_pos]
  have hM_ge : 1 ≤ maxLikelihoodRatio G G' := one_le_maxLikelihoodRatio hG hG' hG'_pos
  have hsum_le : ∑ i ∈ S, G i ≤ maxLikelihoodRatio G G' * ∑ i ∈ S, G' i := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact (div_le_iff₀ (hG'_pos i)).mp (div_le_maxLikelihoodRatio G G' i)
  have hexp_nonneg : 0 ≤ Real.exp ε - 1 := sub_nonneg.mpr (Real.one_le_exp hε)
  have hmul : (Real.exp ε - 1) * ∑ i ∈ S, G i ≤
      (Real.exp ε - 1) * (maxLikelihoodRatio G G' * ∑ i ∈ S, G' i) :=
    mul_le_mul_of_nonneg_left hsum_le hexp_nonneg
  linarith

/-- For probability distributions $G, G'$ with $G'_i > 0$ and $\varepsilon \ge 0$,
`maxCplObjective G G' ε ≤ maxLikelihoodRatio G G'`. -/
lemma maxCplObjective_le_maxLikelihoodRatio [Fintype XHat] [Nonempty XHat] {G G' : XHat → ℝ}
    (hG : IsProbDist G) (hG' : IsProbDist G') (hG'_pos : ∀ i, 0 < G' i)
    {ε : ℝ} (hε : 0 ≤ ε) :
    maxCplObjective G G' ε ≤ maxLikelihoodRatio G G' :=
  Finset.sup'_le Finset.univ_nonempty _ fun S _ ↦
    cplObjective_le_maxLikelihoodRatio hG hG' hG'_pos S hε

/-- For probability distributions $G, G'$ with $G'_i > 0$ and $\varepsilon \ge 0$,
$\mathrm{CPL}^\star(G, G', \varepsilon) \le \ln \max_i \frac{G_i}{G'_i}$. -/
theorem pairwiseCPL_le_log_maxLikelihoodRatio [Fintype XHat] [Nonempty XHat] {G G' : XHat → ℝ}
    (hG : IsProbDist G) (hG' : IsProbDist G') (hG'_pos : ∀ i, 0 < G' i)
    {ε : ℝ} (hε : 0 ≤ ε) :
    pairwiseCPL G G' ε ≤ Real.log (maxLikelihoodRatio G G') :=
  Real.log_le_log (maxCplObjective_pos hG hG' ε)
    (maxCplObjective_le_maxLikelihoodRatio hG hG' hG'_pos hε)

/-- For any singleton $S = \{i_0\}$ with $G'_{i_0} > 0$, `cplObjective {i₀} G G' ε` converges to
$G_{i_0} / G'_{i_0}$ as $\varepsilon \to \infty$. -/
lemma tendsto_cplObjective_singleton_atTop [Fintype XHat] {G G' : XHat → ℝ}
    (hG : IsProbDist G) (hG' : IsProbDist G') {i₀ : XHat} (hG'_pos : 0 < G' i₀) :
    Tendsto (fun ε ↦ cplObjective {i₀} G G' ε) atTop (nhds (G i₀ / G' i₀)) := by
  have heq : (fun ε ↦ cplObjective {i₀} G G' ε) =
      fun ε ↦ ((1 - G i₀) * (Real.exp ε)⁻¹ + G i₀) /
        ((1 - G' i₀) * (Real.exp ε)⁻¹ + G' i₀) := by
    ext ε
    rw [cplObjective_eq_linearFractional hG hG', Finset.sum_singleton, Finset.sum_singleton]
    have hexp_ne : Real.exp ε ≠ 0 := (Real.exp_pos ε).ne'
    have hnum : 1 + (Real.exp ε - 1) * G i₀ =
        Real.exp ε * ((1 - G i₀) * (Real.exp ε)⁻¹ + G i₀) := by
      field_simp [hexp_ne]
      ring
    have hden : 1 + (Real.exp ε - 1) * G' i₀ =
        Real.exp ε * ((1 - G' i₀) * (Real.exp ε)⁻¹ + G' i₀) := by
      field_simp [hexp_ne]
      ring
    rw [hnum, hden, mul_div_mul_left _ _ hexp_ne]
  rw [heq]
  have hinv : Tendsto (fun ε : ℝ ↦ (Real.exp ε)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_exp_atTop
  have hnum_tendsto :
      Tendsto (fun ε : ℝ ↦ (1 - G i₀) * (Real.exp ε)⁻¹ + G i₀) atTop (nhds (G i₀)) := by
    simpa using (hinv.const_mul (1 - G i₀)).add tendsto_const_nhds
  have hden_tendsto :
      Tendsto (fun ε : ℝ ↦ (1 - G' i₀) * (Real.exp ε)⁻¹ + G' i₀) atTop (nhds (G' i₀)) := by
    simpa using (hinv.const_mul (1 - G' i₀)).add tendsto_const_nhds
  exact hnum_tendsto.div hden_tendsto hG'_pos.ne'

/-- Asymptotic saturation of pairwise CPL as $\varepsilon \to \infty$:
$\lim_{\varepsilon \to \infty} \mathrm{CPL}^\star(G, G', \varepsilon) =
\ln \max_{i \in \hat{\mathcal{X}}} \frac{G_i}{G'_i}$. -/
theorem tendsto_pairwiseCPL_atTop [Fintype XHat] [Nonempty XHat] {G G' : XHat → ℝ}
    (hG : IsProbDist G) (hG' : IsProbDist G') (hG'_pos : ∀ i, 0 < G' i) :
    Tendsto (fun ε ↦ pairwiseCPL G G' ε) atTop (nhds (Real.log (maxLikelihoodRatio G G'))) := by
  obtain ⟨i₀, _, hi₀⟩ :=
    Finset.exists_mem_eq_sup' (s := (Finset.univ : Finset XHat)) Finset.univ_nonempty
      (fun i ↦ G i / G' i)
  have hM_eq : maxLikelihoodRatio G G' = G i₀ / G' i₀ := hi₀
  have hM_pos : 0 < maxLikelihoodRatio G G' :=
    lt_of_lt_of_le zero_lt_one (one_le_maxLikelihoodRatio hG hG' hG'_pos)
  have hlow_tendsto :
      Tendsto (fun ε ↦ Real.log (cplObjective {i₀} G G' ε)) atTop
        (nhds (Real.log (maxLikelihoodRatio G G'))) := by
    rw [hM_eq]
    exact (tendsto_cplObjective_singleton_atTop hG hG' (hG'_pos i₀)).log
      (hM_eq ▸ hM_pos).ne'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_tendsto tendsto_const_nhds ?_ ?_
  · refine Filter.Eventually.of_forall fun ε ↦ ?_
    exact Real.log_le_log (cplObjective_pos hG hG' {i₀} ε)
      (le_maxCplObjective {i₀} G G' ε)
  · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with ε hε
    exact pairwiseCPL_le_log_maxLikelihoodRatio hG hG' hG'_pos hε

/-- Supremum of `maxLikelihoodRatio (P x) (P x')` over $(x, x') \in \mathcal{X}_k^2$ equals the
joint supremum of $P(u \mid x) / P(u \mid x')$ over $(x, x', u) \in \mathcal{X}_k^2 \times
\hat{\mathcal{X}}$. -/
lemma sup_maxLikelihoodRatio_eq_sup_triple [Fintype X_k] [Nonempty X_k]
    [Fintype XHat] [Nonempty XHat] (P : X_k → XHat → ℝ) :
    (Finset.univ : Finset (X_k × X_k)).sup' Finset.univ_nonempty
        (fun p ↦ maxLikelihoodRatio (P p.1) (P p.2)) =
      (Finset.univ : Finset (X_k × X_k × XHat)).sup' Finset.univ_nonempty
        (fun p ↦ P p.1 p.2.2 / P p.2.1 p.2.2) := by
  apply le_antisymm
  · refine Finset.sup'_le Finset.univ_nonempty _ fun p _ ↦ ?_
    refine Finset.sup'_le Finset.univ_nonempty _ fun u _ ↦ ?_
    exact Finset.le_sup' (f := fun q : X_k × X_k × XHat ↦ P q.1 q.2.2 / P q.2.1 q.2.2)
      (Finset.mem_univ (p.1, p.2, u))
  · refine Finset.sup'_le Finset.univ_nonempty _ fun q _ ↦ ?_
    calc
      P q.1 q.2.2 / P q.2.1 q.2.2 ≤ maxLikelihoodRatio (P q.1) (P q.2.1) :=
        div_le_maxLikelihoodRatio (P q.1) (P q.2.1) q.2.2
      _ ≤ (Finset.univ : Finset (X_k × X_k)).sup' Finset.univ_nonempty
          (fun p ↦ maxLikelihoodRatio (P p.1) (P p.2)) :=
        Finset.le_sup' (f := fun p : X_k × X_k ↦ maxLikelihoodRatio (P p.1) (P p.2))
          (Finset.mem_univ (q.1, q.2.1))

/-- Upper bound on matrix CPL by the maximum log likelihood ratio: for a positive discrete Markov
kernel $P$ and $\varepsilon \ge 0$, `optimalCPL P ε` is at most
$\ln \max_{x, x' \in \mathcal{X}_k,\, u \in \hat{\mathcal{X}}}
\frac{P(u \mid x)}{P(u \mid x')}$. -/
theorem optimalCPL_le_log_sup_ratio [Fintype X_k] [Nonempty X_k]
    [Fintype XHat] [Nonempty XHat] {P : X_k → XHat → ℝ}
    (hP : IsDiscreteMarkovKernel P) (hP_pos : ∀ x u, 0 < P x u)
    {ε : ℝ} (hε : 0 ≤ ε) :
    optimalCPL P ε ≤
      Real.log
        ((Finset.univ : Finset (X_k × X_k × XHat)).sup' Finset.univ_nonempty
          (fun p ↦ P p.1 p.2.2 / P p.2.1 p.2.2)) := by
  rw [← sup_maxLikelihoodRatio_eq_sup_triple P]
  refine Finset.sup'_le Finset.univ_nonempty _ fun p _ ↦ ?_
  calc
    pairwiseCPL (P p.1) (P p.2) ε ≤ Real.log (maxLikelihoodRatio (P p.1) (P p.2)) :=
      pairwiseCPL_le_log_maxLikelihoodRatio (hP p.1) (hP p.2) (hP_pos p.2) hε
    _ ≤ Real.log
        ((Finset.univ : Finset (X_k × X_k)).sup' Finset.univ_nonempty
          (fun q ↦ maxLikelihoodRatio (P q.1) (P q.2))) := by
      refine Real.log_le_log ?_ ?_
      · exact lt_of_lt_of_le zero_lt_one (one_le_maxLikelihoodRatio (hP p.1) (hP p.2) (hP_pos p.2))
      · exact Finset.le_sup' (f := fun q : X_k × X_k ↦ maxLikelihoodRatio (P q.1) (P q.2))
          (Finset.mem_univ p)

/-- Saturation limit of matrix CPL: for a positive discrete Markov kernel $P$, as
$\varepsilon \to \infty$, `optimalCPL P ε` converges to
$\ln \max_{x, x' \in \mathcal{X}_k,\, u \in \hat{\mathcal{X}}}
\frac{P(u \mid x)}{P(u \mid x')}$. -/
theorem tendsto_optimalCPL_atTop [Fintype X_k] [Nonempty X_k]
    [Fintype XHat] [Nonempty XHat] {P : X_k → XHat → ℝ}
    (hP : IsDiscreteMarkovKernel P) (hP_pos : ∀ x u, 0 < P x u) :
    Tendsto (fun ε ↦ optimalCPL P ε) atTop
      (nhds
        (Real.log
          ((Finset.univ : Finset (X_k × X_k × XHat)).sup' Finset.univ_nonempty
            (fun p ↦ P p.1 p.2.2 / P p.2.1 p.2.2)))) := by
  obtain ⟨p₀, _, hp₀⟩ :=
    Finset.exists_mem_eq_sup' (s := (Finset.univ : Finset (X_k × X_k))) Finset.univ_nonempty
      (fun p ↦ maxLikelihoodRatio (P p.1) (P p.2))
  have hsup_eq :
      (Finset.univ : Finset (X_k × X_k × XHat)).sup' Finset.univ_nonempty
          (fun p ↦ P p.1 p.2.2 / P p.2.1 p.2.2) =
        maxLikelihoodRatio (P p₀.1) (P p₀.2) := by
    rw [← sup_maxLikelihoodRatio_eq_sup_triple P, hp₀]
  have hlow_tendsto :
      Tendsto (fun ε ↦ pairwiseCPL (P p₀.1) (P p₀.2) ε) atTop
        (nhds
          (Real.log
            ((Finset.univ : Finset (X_k × X_k × XHat)).sup' Finset.univ_nonempty
              (fun p ↦ P p.1 p.2.2 / P p.2.1 p.2.2)))) := by
    rw [hsup_eq]
    exact tendsto_pairwiseCPL_atTop (hP p₀.1) (hP p₀.2) (hP_pos p₀.2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_tendsto tendsto_const_nhds ?_ ?_
  · refine Filter.Eventually.of_forall fun ε ↦ ?_
    exact pairwiseCPL_le_optimalCPL P p₀.1 p₀.2 ε
  · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with ε hε
    exact optimalCPL_le_log_sup_ratio hP hP_pos hε

end AsymptoticSaturation

/-! ### Section 4.2.2: Shared Sparsity & $(\alpha, \gamma, \delta)$ Definitions -/

section SparsityAndAlphaGammaDelta

variable {XHat : Type*}

/-- Sparsity slack vector $\tilde{\delta}_i = G_i$ if $G'_i = 0$ and $0$ otherwise. -/
@[expose]
noncomputable def tildeDeltaVec (G G' : XHat → ℝ) (i : XHat) : ℝ :=
  if G' i = 0 then G i else 0

/-- Unfolding formula for `tildeDeltaVec`. -/
lemma tildeDeltaVec_def (G G' : XHat → ℝ) :
    tildeDeltaVec G G' = fun i ↦ if G' i = 0 then G i else 0 := rfl

/-- Pointwise evaluation formula for `tildeDeltaVec`. -/
@[simp, grind =]
lemma tildeDeltaVec_apply (G G' : XHat → ℝ) (i : XHat) :
    tildeDeltaVec G G' i = if G' i = 0 then G i else 0 := rfl

/-- Sparsity slack vector $\hat{\delta}_i = G'_i$ if $G_i = 0$ and $0$ otherwise. -/
@[expose]
noncomputable def hatDeltaVec (G G' : XHat → ℝ) (i : XHat) : ℝ :=
  if G i = 0 then G' i else 0

/-- Unfolding formula for `hatDeltaVec`. -/
lemma hatDeltaVec_def (G G' : XHat → ℝ) :
    hatDeltaVec G G' = fun i ↦ if G i = 0 then G' i else 0 := rfl

/-- Pointwise evaluation formula for `hatDeltaVec`. -/
@[simp, grind =]
lemma hatDeltaVec_apply (G G' : XHat → ℝ) (i : XHat) :
    hatDeltaVec G G' i = if G i = 0 then G' i else 0 := rfl

/-- Symmetry relation `hatDeltaVec G G' i = tildeDeltaVec G' G i`. -/
@[simp]
lemma hatDeltaVec_eq_tildeDeltaVec_swap (G G' : XHat → ℝ) (i : XHat) :
    hatDeltaVec G G' i = tildeDeltaVec G' G i := rfl

/-- Nonnegativity of `tildeDeltaVec G G' i` when $0 \le G_i$. -/
lemma tildeDeltaVec_nonneg {G G' : XHat → ℝ} {i : XHat} (hG : 0 ≤ G i) :
    0 ≤ tildeDeltaVec G G' i := by
  rw [tildeDeltaVec_apply]
  split_ifs
  · exact hG
  · exact le_rfl

/-- Nonnegativity of `hatDeltaVec G G' i` when $0 \le G'_i$. -/
lemma hatDeltaVec_nonneg {G G' : XHat → ℝ} {i : XHat} (hG' : 0 ≤ G' i) :
    0 ≤ hatDeltaVec G G' i :=
  tildeDeltaVec_nonneg hG'

/-- Upper bound `tildeDeltaVec G G' i ≤ G i` when $0 \le G_i$. -/
lemma tildeDeltaVec_le {G G' : XHat → ℝ} {i : XHat} (hG : 0 ≤ G i) :
    tildeDeltaVec G G' i ≤ G i := by
  rw [tildeDeltaVec_apply]
  split_ifs
  · exact le_rfl
  · exact hG

/-- Upper bound `hatDeltaVec G G' i ≤ G' i` when $0 \le G'_i$. -/
lemma hatDeltaVec_le {G G' : XHat → ℝ} {i : XHat} (hG' : 0 ≤ G' i) :
    hatDeltaVec G G' i ≤ G' i :=
  tildeDeltaVec_le hG'

/-- Sparsity-aware log-ratio parameter
$\alpha = \ln \max_{i \in \hat{\mathcal{X}},\, G'_i \ne 0} \frac{G_i}{G'_i}$
(where $G_i / 0 = 0$ in $\mathbb{R}$). -/
@[expose]
noncomputable def sparseAlphaParam [Fintype XHat] [Nonempty XHat]
    (G G' : XHat → ℝ) : ℝ :=
  Real.log ((Finset.univ : Finset XHat).sup' Finset.univ_nonempty fun i ↦ G i / G' i)

/-- Unfolding formula for `sparseAlphaParam`. -/
lemma sparseAlphaParam_def [Fintype XHat] [Nonempty XHat] (G G' : XHat → ℝ) :
    sparseAlphaParam G G' =
      Real.log ((Finset.univ : Finset XHat).sup' Finset.univ_nonempty fun i ↦ G i / G' i) := rfl

/-- Pointwise evaluation formula for `sparseAlphaParam`. -/
@[simp, grind =]
lemma sparseAlphaParam_apply [Fintype XHat] [Nonempty XHat] (G G' : XHat → ℝ) :
    sparseAlphaParam G G' =
      Real.log ((Finset.univ : Finset XHat).sup' Finset.univ_nonempty fun i ↦ G i / G' i) := rfl

/-- Sparsity-aware reverse log-ratio parameter
$\gamma = \ln \max_{i \in \hat{\mathcal{X}},\, G_i \ne 0} \frac{G'_i}{G_i}$
(where $G'_i / 0 = 0$ in $\mathbb{R}$). -/
@[expose]
noncomputable def sparseGammaParam [Fintype XHat] [Nonempty XHat]
    (G G' : XHat → ℝ) : ℝ :=
  Real.log ((Finset.univ : Finset XHat).sup' Finset.univ_nonempty fun i ↦ G' i / G i)

/-- Unfolding formula for `sparseGammaParam`. -/
lemma sparseGammaParam_def [Fintype XHat] [Nonempty XHat] (G G' : XHat → ℝ) :
    sparseGammaParam G G' =
      Real.log ((Finset.univ : Finset XHat).sup' Finset.univ_nonempty fun i ↦ G' i / G i) := rfl

/-- Pointwise evaluation formula for `sparseGammaParam`. -/
@[simp, grind =]
lemma sparseGammaParam_apply [Fintype XHat] [Nonempty XHat] (G G' : XHat → ℝ) :
    sparseGammaParam G G' =
      Real.log ((Finset.univ : Finset XHat).sup' Finset.univ_nonempty fun i ↦ G' i / G i) := rfl

/-- Symmetry relation `sparseGammaParam G G' = sparseAlphaParam G' G`. -/
lemma sparseGammaParam_eq_sparseAlphaParam_swap [Fintype XHat] [Nonempty XHat]
    (G G' : XHat → ℝ) :
    sparseGammaParam G G' = sparseAlphaParam G' G := rfl

/-- Aggregate sparsity parameter
$\delta = \max\left\{\sum_{i \in \hat{\mathcal{X}}} \tilde{\delta}_i,\,
\sum_{i \in \hat{\mathcal{X}}} \hat{\delta}_i\right\}$. -/
@[expose]
noncomputable def sparseDeltaParam [Fintype XHat] (G G' : XHat → ℝ) : ℝ :=
  max (∑ i : XHat, tildeDeltaVec G G' i) (∑ i : XHat, hatDeltaVec G G' i)

/-- Unfolding formula for `sparseDeltaParam`. -/
lemma sparseDeltaParam_def [Fintype XHat] (G G' : XHat → ℝ) :
    sparseDeltaParam G G' =
      max (∑ i : XHat, tildeDeltaVec G G' i) (∑ i : XHat, hatDeltaVec G G' i) := rfl

/-- Pointwise evaluation formula for `sparseDeltaParam`. -/
@[simp, grind =]
lemma sparseDeltaParam_apply [Fintype XHat] (G G' : XHat → ℝ) :
    sparseDeltaParam G G' =
      max (∑ i : XHat, tildeDeltaVec G G' i) (∑ i : XHat, hatDeltaVec G G' i) := rfl

/-- Symmetry of `sparseDeltaParam`: `sparseDeltaParam G G' = sparseDeltaParam G' G`. -/
lemma sparseDeltaParam_comm [Fintype XHat] (G G' : XHat → ℝ) :
    sparseDeltaParam G G' = sparseDeltaParam G' G :=
  max_comm _ _

/-- Nonnegativity of `sparseDeltaParam G G'` when `G` is a probability distribution. -/
lemma sparseDeltaParam_nonneg [Fintype XHat] {G G' : XHat → ℝ} (hG : IsProbDist G) :
    0 ≤ sparseDeltaParam G G' := by
  rw [sparseDeltaParam_apply]
  exact le_trans (Finset.sum_nonneg fun i _ ↦ tildeDeltaVec_nonneg (hG.nonneg i)) (le_max_left _ _)

/-- Sparsity slack bound for $G_i$ in terms of $e^\alpha G'_i + \tilde{\delta}_i$:
if $G'_i \ge 0$ and there is at least one shared support index $j$ with $G_j > 0$ and
$G'_j > 0$, then $G_i \le e^{\mathrm{sparseAlphaParam}(G, G')} G'_i + \tilde{\delta}_i$. -/
theorem le_exp_sparseAlphaParam_mul_add_tildeDeltaVec [Fintype XHat] [Nonempty XHat]
    {G G' : XHat → ℝ} {i : XHat} (hG'i : 0 ≤ G' i)
    (hpos : ∃ j : XHat, 0 < G j ∧ 0 < G' j) :
    G i ≤ Real.exp (sparseAlphaParam G G') * G' i + tildeDeltaVec G G' i := by
  obtain ⟨j, hGj, hG'j⟩ := hpos
  have hsup_pos : 0 < (Finset.univ : Finset XHat).sup' Finset.univ_nonempty
      (fun k ↦ G k / G' k) := by
    exact lt_of_lt_of_le (div_pos hGj hG'j)
      (Finset.le_sup' (f := fun k ↦ G k / G' k) (Finset.mem_univ j))
  rw [sparseAlphaParam_apply, Real.exp_log hsup_pos, tildeDeltaVec_apply]
  by_cases h0 : G' i = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte, add_zero]
    have hG'i_pos : 0 < G' i := lt_of_le_of_ne hG'i (Ne.symm h0)
    exact (div_le_iff₀ hG'i_pos).mp
      (Finset.le_sup' (f := fun k ↦ G k / G' k) (Finset.mem_univ i))

/-- Sparsity slack bound for $G'_i$ in terms of $e^\gamma G_i + \hat{\delta}_i$:
if $G_i \ge 0$ and there is at least one shared support index $j$ with $G_j > 0$ and
$G'_j > 0$, then $G'_i \le e^{\mathrm{sparseGammaParam}(G, G')} G_i + \hat{\delta}_i$. -/
theorem le_exp_sparseGammaParam_mul_add_hatDeltaVec [Fintype XHat] [Nonempty XHat]
    {G G' : XHat → ℝ} {i : XHat} (hGi : 0 ≤ G i)
    (hpos : ∃ j : XHat, 0 < G j ∧ 0 < G' j) :
    G' i ≤ Real.exp (sparseGammaParam G G') * G i + hatDeltaVec G G' i := by
  obtain ⟨j, hGj, hG'j⟩ := hpos
  exact le_exp_sparseAlphaParam_mul_add_tildeDeltaVec hGi ⟨j, hG'j, hGj⟩

/-- Piecewise closed-form CPL upper bound $\mathrm{CPL}(\alpha, \gamma, \delta, \varepsilon)$
characterized by the Dependency Triad parameters $(\alpha, \gamma, \delta)$ at privacy budget
$\varepsilon$. -/
@[expose]
noncomputable def alphaGammaDeltaCPL (α γ δ ε : ℝ) : ℝ :=
  if Real.exp α - 1 - δ * (Real.exp ε - 1) < 0 then
    Real.log (1 + δ * (Real.exp ε - 1))
  else
    Real.log
      ((Real.exp α + δ - Real.exp α * δ - δ * Real.exp ε +
          Real.exp (α + ε) * (-1 + Real.exp γ + δ) - 1) /
        (δ * (Real.exp ε - 1) - Real.exp ε +
          Real.exp γ * (-1 + Real.exp α + δ + Real.exp ε - δ * Real.exp ε)))

/-- Unfolding formula for `alphaGammaDeltaCPL`. -/
lemma alphaGammaDeltaCPL_def (α γ δ ε : ℝ) :
    alphaGammaDeltaCPL α γ δ ε =
      if Real.exp α - 1 - δ * (Real.exp ε - 1) < 0 then
        Real.log (1 + δ * (Real.exp ε - 1))
      else
        Real.log
          ((Real.exp α + δ - Real.exp α * δ - δ * Real.exp ε +
              Real.exp (α + ε) * (-1 + Real.exp γ + δ) - 1) /
            (δ * (Real.exp ε - 1) - Real.exp ε +
              Real.exp γ * (-1 + Real.exp α + δ + Real.exp ε - δ * Real.exp ε))) := rfl

/-- Pointwise evaluation formula for `alphaGammaDeltaCPL`. -/
@[simp, grind =]
lemma alphaGammaDeltaCPL_apply (α γ δ ε : ℝ) :
    alphaGammaDeltaCPL α γ δ ε =
      if Real.exp α - 1 - δ * (Real.exp ε - 1) < 0 then
        Real.log (1 + δ * (Real.exp ε - 1))
      else
        Real.log
          ((Real.exp α + δ - Real.exp α * δ - δ * Real.exp ε +
              Real.exp (α + ε) * (-1 + Real.exp γ + δ) - 1) /
            (δ * (Real.exp ε - 1) - Real.exp ε +
              Real.exp γ * (-1 + Real.exp α + δ + Real.exp ε - δ * Real.exp ε))) := rfl

/-- First branch of `alphaGammaDeltaCPL` when $e^\alpha - 1 - \delta(e^\varepsilon - 1) < 0$. -/
lemma alphaGammaDeltaCPL_of_lt {α γ δ ε : ℝ}
    (h : Real.exp α - 1 - δ * (Real.exp ε - 1) < 0) :
    alphaGammaDeltaCPL α γ δ ε = Real.log (1 + δ * (Real.exp ε - 1)) := by
  simp only [alphaGammaDeltaCPL_apply, h, ↓reduceIte]

/-- Second branch of `alphaGammaDeltaCPL` when $0 \le e^\alpha - 1 - \delta(e^\varepsilon - 1)$. -/
lemma alphaGammaDeltaCPL_of_nonneg {α γ δ ε : ℝ}
    (h : 0 ≤ Real.exp α - 1 - δ * (Real.exp ε - 1)) :
    alphaGammaDeltaCPL α γ δ ε =
      Real.log
        ((Real.exp α + δ - Real.exp α * δ - δ * Real.exp ε +
            Real.exp (α + ε) * (-1 + Real.exp γ + δ) - 1) /
          (δ * (Real.exp ε - 1) - Real.exp ε +
            Real.exp γ * (-1 + Real.exp α + δ + Real.exp ε - δ * Real.exp ε))) := by
  simp only [alphaGammaDeltaCPL_apply, not_lt.mpr h, ↓reduceIte]

/-- Intersection coordinate $g'(\alpha, \gamma, \delta) =
\frac{(e^\gamma - 1)(1 - \delta)}{e^{\alpha + \gamma} - 1}$ of the two active affine boundary
constraints in the $(\alpha, \gamma, \delta)$ CPL optimization problem. -/
@[expose]
noncomputable def optGPrime (α γ δ : ℝ) : ℝ :=
  (Real.exp γ - 1) * (1 - δ) / (Real.exp (α + γ) - 1)

/-- Unfolding formula for `optGPrime`. -/
lemma optGPrime_def (α γ δ : ℝ) :
    optGPrime α γ δ = (Real.exp γ - 1) * (1 - δ) / (Real.exp (α + γ) - 1) := rfl

/-- Pointwise evaluation formula for `optGPrime`. -/
@[simp, grind =]
lemma optGPrime_apply (α γ δ : ℝ) :
    optGPrime α γ δ = (Real.exp γ - 1) * (1 - δ) / (Real.exp (α + γ) - 1) := rfl

/-- Algebraic fraction identity equating the linear-fractional expression in `optGPrime` with the
second-branch rational expression of `alphaGammaDeltaCPL` whenever $\alpha + \gamma \ne 0$. -/
lemma altRep_div_eq_alphaGammaDelta_div {α γ δ ε : ℝ} (hαγ : α + γ ≠ 0) :
    (1 + (Real.exp α * optGPrime α γ δ + δ) * (Real.exp ε - 1)) /
        (1 + optGPrime α γ δ * (Real.exp ε - 1)) =
      (Real.exp α + δ - Real.exp α * δ - δ * Real.exp ε +
          Real.exp (α + ε) * (-1 + Real.exp γ + δ) - 1) /
        (δ * (Real.exp ε - 1) - Real.exp ε +
          Real.exp γ * (-1 + Real.exp α + δ + Real.exp ε - δ * Real.exp ε)) := by
  have hD : Real.exp (α + γ) - 1 ≠ 0 := by
    simp [sub_eq_zero, hαγ]
  have hnum : 1 + (Real.exp α * optGPrime α γ δ + δ) * (Real.exp ε - 1) =
      (Real.exp α + δ - Real.exp α * δ - δ * Real.exp ε +
          Real.exp (α + ε) * (-1 + Real.exp γ + δ) - 1) /
        (Real.exp (α + γ) - 1) := by
    rw [optGPrime_apply, eq_div_iff hD]
    have h₁ : (1 + (Real.exp α * ((Real.exp γ - 1) * (1 - δ) / (Real.exp (α + γ) - 1)) + δ) *
        (Real.exp ε - 1)) * (Real.exp (α + γ) - 1) =
        (Real.exp (α + γ) - 1) +
          (Real.exp α * ((Real.exp γ - 1) * (1 - δ)) + δ * (Real.exp (α + γ) - 1)) *
            (Real.exp ε - 1) := by
      field_simp [hD]
    rw [h₁, Real.exp_add α γ, Real.exp_add α ε]
    ring
  have hden : 1 + optGPrime α γ δ * (Real.exp ε - 1) =
      (δ * (Real.exp ε - 1) - Real.exp ε +
          Real.exp γ * (-1 + Real.exp α + δ + Real.exp ε - δ * Real.exp ε)) /
        (Real.exp (α + γ) - 1) := by
    rw [optGPrime_apply, eq_div_iff hD]
    have h₂ : (1 + (Real.exp γ - 1) * (1 - δ) / (Real.exp (α + γ) - 1) * (Real.exp ε - 1)) *
        (Real.exp (α + γ) - 1) =
        (Real.exp (α + γ) - 1) + (Real.exp γ - 1) * (1 - δ) * (Real.exp ε - 1) := by
      field_simp [hD]
    rw [h₂, Real.exp_add α γ]
    ring
  rw [hnum, hden, div_div_div_cancel_right₀ hD]

/-- Alternative linear-fractional representation of `alphaGammaDeltaCPL` in the active intersection
regime $0 \le e^\alpha - 1 - \delta(e^\varepsilon - 1)$ for $\alpha > 0$ and $\gamma > 0$:
$\mathrm{CPL}(\alpha, \gamma, \delta, \varepsilon) =
\ln \frac{1 + (e^\alpha g' + \delta)(e^\varepsilon - 1)}{1 + g'(e^\varepsilon - 1)}$,
where $g' = \mathrm{optGPrime}(\alpha, \gamma, \delta)$. -/
theorem alphaGammaDeltaCPL_eq_altRep {α γ δ ε : ℝ}
    (hα : 0 < α) (hγ : 0 < γ)
    (hbranch : 0 ≤ Real.exp α - 1 - δ * (Real.exp ε - 1)) :
    alphaGammaDeltaCPL α γ δ ε =
      Real.log
        ((1 + (Real.exp α * optGPrime α γ δ + δ) * (Real.exp ε - 1)) /
          (1 + optGPrime α γ δ * (Real.exp ε - 1))) := by
  rw [alphaGammaDeltaCPL_of_nonneg hbranch,
    altRep_div_eq_alphaGammaDelta_div (add_pos hα hγ).ne']

/-- Joint non-vacuity witness on binary attributes (`Bool`): the conditional distribution
$P(u \mid x) = \frac{3}{4} \mathbf{1}_{u = x} + \frac{1}{4} \mathbf{1}_{u \ne x}$ and binary
randomized-response mechanism $M(y \mid u) = \frac{3}{4} \mathbf{1}_{y = u} +
\frac{1}{4} \mathbf{1}_{y \ne u}$ with privacy budget $\varepsilon = \ln 3 > 0$ jointly satisfy all
hypotheses of `mechanismCPL_le_optimalCPL`, `tendsto_optimalCPL_atTop`, and
`le_exp_sparseAlphaParam_mul_add_tildeDeltaVec` with distinct conditional rows. -/
theorem exists_nondegenerate_ldp_cpl_witness :
    ∃ (P M : Bool → Bool → ℝ) (ε : ℝ),
      0 < ε ∧ P true ≠ P false ∧
      IsDiscreteMarkovKernel P ∧ IsLocalDP M ε ∧
      (∀ x u, 0 < P x u) ∧ (∀ x' y, 0 < compKernel P M x' y) ∧
      mechanismCPL P M ≤ optimalCPL P ε := by
  let P : Bool → Bool → ℝ := fun x u ↦ if x = u then 3 / 4 else 1 / 4
  let M : Bool → Bool → ℝ := fun u y ↦ if u = y then 3 / 4 else 1 / 4
  have hP : IsDiscreteMarkovKernel P := by
    rw [isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
    refine ⟨fun x u ↦ by cases x <;> cases u <;> norm_num [P],
      fun x ↦ by cases x <;> (simp [P]; norm_num)⟩
  have hM : IsLocalDP M (Real.log 3) := by
    rw [isLocalDP_iff_pointwise]
    refine ⟨Real.log_nonneg (by norm_num), hP, fun u u' y ↦ ?_⟩
    rw [Real.exp_log (by norm_num)]
    cases u <;> cases u' <;> cases y <;> norm_num [M]
  have hP_pos : ∀ x u : Bool, 0 < P x u := fun x u ↦ by
    cases x <;> cases u <;> norm_num [P]
  have hcomp_pos : ∀ x' y : Bool, 0 < compKernel P M x' y := fun x' y ↦ by
    cases x' <;> cases y <;> (simp [compKernel_apply, P, M]; norm_num)
  have hne : P true ≠ P false := by
    intro h
    have h0 := congr_fun h true
    norm_num [P] at h0
  exact ⟨P, M, Real.log 3, Real.log_pos (by norm_num), hne, hP, hM, hP_pos, hcomp_pos,
    mechanismCPL_le_optimalCPL hP hM hcomp_pos⟩

end SparsityAndAlphaGammaDelta

end Papers.arxiv_2608_03737
