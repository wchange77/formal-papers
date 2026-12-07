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
# Likelihood-Ratio Approximation and Swapped Parameter Ordering

This module formalizes the two-parameter $(\alpha, \gamma)$ likelihood-ratio approximation theory
(Section 4.2.1, Appendix C, and Appendix D) of Sandaru Jayawardana, Sennur Ulukus, Ming Ding, and
Kanchana Thilakarathna, *Dependency Triad: A Metric to Quantify the Dependencies Between Attributes
for Local Differential Privacy* (`arXiv:2608.03737v1`):

1. **Elementwise ratio vectors and two-parameter $(\alpha, \gamma)$ CPL bound**: elementwise ratio
   `ratioVec`, closed-form linear-fractional maximum `alphaGammaObjBound`, logarithmic CPL
   estimator `alphaGammaCPL`, connection to `alphaGammaDeltaCPL` at $\delta = 0$, and the relaxed
   linear-fractional upper bound `cplObjective_le_alphaGammaObjBound`.
2. **Boundary ratio vectors and exact two-point reduction**: ratio-sharing predicates
   `IsRatioSharingPair` and `IsPosRatioSharingPair`, exact attainment on boundary ratio vectors in
   $\{e^\alpha, e^{-\gamma}\}^{\hat{\mathcal{X}}}$, two-element alphabet specialization, and
   supremum identities over $\mathcal{H}(Q)$, $\mathcal{H}_+(Q)$, and $\tilde{\mathcal{H}}$.
3. **Asymmetry between $(\alpha, \gamma)$ and swapped $(\gamma, \alpha)$ characterizations**:
   exact rational difference identity `alphaGammaObjBound_sub_swap` and ordering equivalence
   $\alpha_1 \ge \gamma_1 \iff U_1 \ge U_2$.

## Main declarations

- `Papers.arxiv_2608_03737.ratioVec`,
  `Papers.arxiv_2608_03737.alphaGammaObjBound`,
  `Papers.arxiv_2608_03737.alphaGammaCPL`,
  `Papers.arxiv_2608_03737.alphaGammaObjBound_eq_altRep`,
  `Papers.arxiv_2608_03737.alphaGammaCPL_eq_alphaGammaDeltaCPL_zero`,
  `Papers.arxiv_2608_03737.cplObjective_le_alphaGammaObjBound`,
  `Papers.arxiv_2608_03737.pairwiseCPL_le_alphaGammaCPL`: ratio vector, $(\alpha, \gamma)$
  closed-form objective and CPL bounds, and relaxed optimization inequality.
- `Papers.arxiv_2608_03737.IsRatioSharingPair`,
  `Papers.arxiv_2608_03737.IsPosRatioSharingPair`,
  `Papers.arxiv_2608_03737.cplObjective_filter_eq_alphaGammaObjBound_of_boundary`,
  `Papers.arxiv_2608_03737.pairwiseCPL_eq_alphaGammaCPL_of_boundary`,
  `Papers.arxiv_2608_03737.exists_isPosRatioSharingPair_of_boundary`,
  `Papers.arxiv_2608_03737.pairwiseCPL_eq_alphaGammaCPL_of_card_two`: boundary ratio optimization
  and two-element alphabet specialization.
- `Papers.arxiv_2608_03737.sSup_pairwiseCPL_isRatioSharingPair_eq_alphaGammaCPL`,
  `Papers.arxiv_2608_03737.sSup_pairwiseCPL_isPosRatioSharingPair_eq_alphaGammaCPL`,
  `Papers.arxiv_2608_03737.sSup_pairwiseCPL_eq_sSup_boundary_eq_alphaGammaCPL`: exact supremum
  characterizations of CPL over ratio-sharing families.
- `Papers.arxiv_2608_03737.alphaGammaObjBound_sub_swap`,
  `Papers.arxiv_2608_03737.alphaGammaObjBound_ge_swap_iff`,
  `Papers.arxiv_2608_03737.alphaGammaCPL_ge_swap_iff`: swap difference identity and parameter
  ordering equivalence.

## Source correspondence

From `arXiv:2608.03737`:

- Section 4.2 (`paper/4-methodology.tex:70-98`) and Appendix C (`paper/proof_thm_ratio.tex:1-88`),
  Proposition C.1, Corollary C.2, and Theorem 4.1:
  `ratioVec`, `alphaGammaObjBound`, `alphaGammaCPL`, `cplObjective_le_alphaGammaObjBound`,
  `IsRatioSharingPair`, `IsPosRatioSharingPair`,
  `cplObjective_filter_eq_alphaGammaObjBound_of_boundary`,
  `pairwiseCPL_eq_alphaGammaCPL_of_boundary`, `exists_isPosRatioSharingPair_of_boundary`,
  `pairwiseCPL_eq_alphaGammaCPL_of_card_two`,
  `sSup_pairwiseCPL_isRatioSharingPair_eq_alphaGammaCPL`,
  `sSup_pairwiseCPL_isPosRatioSharingPair_eq_alphaGammaCPL`,
  `sSup_pairwiseCPL_eq_sSup_boundary_eq_alphaGammaCPL`.
- Section 4.2.1 (`paper/4-methodology.tex:100-104`) and Appendix D (`main.tex:530-558`),
  Corollary 4.2:
  `sparseAlphaParam_swap`, `sparseGammaParam_swap`, `alphaGammaObjBound_sub_swap`,
  `alphaGammaObjBound_ge_swap_iff`, `alphaGammaCPL_ge_swap_iff`.

## Formalization Notes

None in the results covered by this module.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2608_03737

open Filter InformationTheory ProbabilityTheory

/-! ### Section 4.2.1 & Appendix C: Likelihood-Ratio Approximation -/

section LikelihoodRatioApproximation

variable {XHat : Type*}

/-- Elementwise ratio vector $Q = G \oslash G' = (G_i / G'_i)_{i \in \hat{\mathcal{X}}}$
between two real vectors $G, G' : \hat{\mathcal{X}} \to \mathbb{R}$. -/
@[expose]
noncomputable def ratioVec (G G' : XHat → ℝ) (i : XHat) : ℝ :=
  G i / G' i

/-- Unfolding formula for `ratioVec`. -/
lemma ratioVec_def (G G' : XHat → ℝ) :
    ratioVec G G' = fun i ↦ G i / G' i := rfl

/-- Pointwise evaluation formula for `ratioVec`. -/
@[simp, grind =]
lemma ratioVec_apply (G G' : XHat → ℝ) (i : XHat) :
    ratioVec G G' i = G i / G' i := rfl

/-- Two-parameter $(\alpha, \gamma)$ closed-form CPL objective upper bound
$F^\star(\alpha, \gamma, \varepsilon) =
\frac{e^\alpha - 1 + e^{\alpha + \varepsilon}(e^\gamma - 1)}
{e^\varepsilon (e^\gamma - 1) + e^\gamma (e^\alpha - 1)}$. -/
@[expose]
noncomputable def alphaGammaObjBound (α γ ε : ℝ) : ℝ :=
  (Real.exp α - 1 + Real.exp (α + ε) * (Real.exp γ - 1)) /
    (Real.exp ε * (Real.exp γ - 1) + Real.exp γ * (Real.exp α - 1))

/-- Unfolding formula for `alphaGammaObjBound`. -/
lemma alphaGammaObjBound_def (α γ ε : ℝ) :
    alphaGammaObjBound α γ ε =
      (Real.exp α - 1 + Real.exp (α + ε) * (Real.exp γ - 1)) /
        (Real.exp ε * (Real.exp γ - 1) + Real.exp γ * (Real.exp α - 1)) := rfl

/-- Pointwise evaluation formula for `alphaGammaObjBound`. -/
@[simp, grind =]
lemma alphaGammaObjBound_apply (α γ ε : ℝ) :
    alphaGammaObjBound α γ ε =
      (Real.exp α - 1 + Real.exp (α + ε) * (Real.exp γ - 1)) /
        (Real.exp ε * (Real.exp γ - 1) + Real.exp γ * (Real.exp α - 1)) := rfl

/-- Two-parameter $(\alpha, \gamma)$ closed-form Correlation-Induced Privacy Leakage bound
$\mathrm{CPL}(\alpha, \gamma, \varepsilon) = \ln F^\star(\alpha, \gamma, \varepsilon)$. -/
@[expose]
noncomputable def alphaGammaCPL (α γ ε : ℝ) : ℝ :=
  Real.log (alphaGammaObjBound α γ ε)

/-- Unfolding formula for `alphaGammaCPL`. -/
lemma alphaGammaCPL_def (α γ ε : ℝ) :
    alphaGammaCPL α γ ε = Real.log (alphaGammaObjBound α γ ε) := rfl

/-- Pointwise evaluation formula for `alphaGammaCPL`. -/
@[simp, grind =]
lemma alphaGammaCPL_apply (α γ ε : ℝ) :
    alphaGammaCPL α γ ε = Real.log (alphaGammaObjBound α γ ε) := rfl

/-- At $\delta = 0$ and $\alpha > 0$, `alphaGammaCPL α γ ε` coincides with
`alphaGammaDeltaCPL α γ 0 ε`. -/
theorem alphaGammaCPL_eq_alphaGammaDeltaCPL_zero {α γ ε : ℝ} (hα : 0 < α) :
    alphaGammaCPL α γ ε = alphaGammaDeltaCPL α γ 0 ε := by
  have hbranch : 0 ≤ Real.exp α - 1 - 0 * (Real.exp ε - 1) := by
    have h1 : 1 ≤ Real.exp α := Real.one_le_exp hα.le
    linarith
  rw [alphaGammaDeltaCPL_of_nonneg hbranch, alphaGammaCPL_apply, alphaGammaObjBound_apply]
  congr 1
  ring

/-- For $\alpha > 0$ and $\gamma > 0$, the intersection coordinate
`optGPrime α γ 0 = (e^\gamma - 1) / (e^{\alpha + \gamma} - 1)` is strictly positive. -/
lemma optGPrime_zero_pos {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ) :
    0 < optGPrime α γ 0 := by
  rw [optGPrime_apply]
  have hnum : 0 < (Real.exp γ - 1) * (1 - 0) := by
    linarith [Real.one_lt_exp_iff.mpr hγ]
  have hden : 0 < Real.exp (α + γ) - 1 := by
    linarith [Real.one_lt_exp_iff.mpr (add_pos hα hγ)]
  exact div_pos hnum hden

/-- For $\alpha > 0$ and $\gamma > 0$, `optGPrime α γ 0 < 1`. -/
lemma optGPrime_zero_lt_one {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ) :
    optGPrime α γ 0 < 1 := by
  rw [optGPrime_apply]
  have hden : 0 < Real.exp (α + γ) - 1 := by
    linarith [Real.one_lt_exp_iff.mpr (add_pos hα hγ)]
  rw [div_lt_iff₀ hden]
  have hlt : Real.exp γ < Real.exp (α + γ) :=
    Real.exp_lt_exp.mpr (by linarith)
  linarith

/-- Alternative linear-fractional representation of `alphaGammaObjBound` via `optGPrime α γ 0`:
for $\alpha + \gamma \ne 0$,
$F^\star(\alpha, \gamma, \varepsilon) =
\frac{1 + e^\alpha \mathrm{optGPrime}(\alpha, \gamma, 0)(e^\varepsilon - 1)}
{1 + \mathrm{optGPrime}(\alpha, \gamma, 0)(e^\varepsilon - 1)}$. -/
theorem alphaGammaObjBound_eq_altRep {α γ ε : ℝ} (hα : 0 < α) (hγ : 0 < γ) :
    alphaGammaObjBound α γ ε =
      (1 + Real.exp α * optGPrime α γ 0 * (Real.exp ε - 1)) /
        (1 + optGPrime α γ 0 * (Real.exp ε - 1)) := by
  have h := altRep_div_eq_alphaGammaDelta_div (δ := 0) (ε := ε) (add_pos hα hγ).ne'
  rw [alphaGammaObjBound_apply]
  have h1 : (Real.exp α - 1 + Real.exp (α + ε) * (Real.exp γ - 1)) /
      (Real.exp ε * (Real.exp γ - 1) + Real.exp γ * (Real.exp α - 1)) =
      (Real.exp α + 0 - Real.exp α * 0 - 0 * Real.exp ε +
          Real.exp (α + ε) * (-1 + Real.exp γ + 0) - 1) /
        (0 * (Real.exp ε - 1) - Real.exp ε +
          Real.exp γ * (-1 + Real.exp α + 0 + Real.exp ε - 0 * Real.exp ε)) := by
    congr 1 <;> ring
  rw [h1, ← h]
  simp only [add_zero]

/-- For $\alpha > 0$, $\gamma > 0$, and $\varepsilon \ge 0$, `1 ≤ alphaGammaObjBound α γ ε`. -/
theorem one_le_alphaGammaObjBound {α γ ε : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hε : 0 ≤ ε) :
    1 ≤ alphaGammaObjBound α γ ε := by
  rw [alphaGammaObjBound_eq_altRep hα hγ]
  have hg : 0 < optGPrime α γ 0 := optGPrime_zero_pos hα hγ
  have hexp : 0 ≤ Real.exp ε - 1 := sub_nonneg.mpr (Real.one_le_exp hε)
  have hden : 0 < 1 + optGPrime α γ 0 * (Real.exp ε - 1) := by
    linarith [mul_nonneg hg.le hexp]
  rw [le_div_iff₀ hden]
  have hα1 : 1 ≤ Real.exp α := Real.one_le_exp hα.le
  have hprod : 0 ≤ optGPrime α γ 0 * (Real.exp ε - 1) := mul_nonneg hg.le hexp
  nlinarith

/-- For $\alpha > 0$, $\gamma > 0$, and $\varepsilon \ge 0$, `0 < alphaGammaObjBound α γ ε`. -/
lemma alphaGammaObjBound_pos {α γ ε : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hε : 0 ≤ ε) :
    0 < alphaGammaObjBound α γ ε :=
  lt_of_lt_of_le zero_lt_one (one_le_alphaGammaObjBound hα hγ hε)

/-- For $\alpha > 0$, $\gamma > 0$, and $\varepsilon \ge 0$, `0 ≤ alphaGammaCPL α γ ε`. -/
lemma alphaGammaCPL_nonneg {α γ ε : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hε : 0 ≤ ε) :
    0 ≤ alphaGammaCPL α γ ε :=
  Real.log_nonneg (one_le_alphaGammaObjBound hα hγ hε)

/-- Helper monotonicity for affine-numerator linear-fractional functions
$x \mapsto \frac{1 + (a x + b)(e^\varepsilon - 1)}{1 + x(e^\varepsilon - 1)}$. -/
private lemma affineFrac_le_of_nonneg {a b ε x₁ x₂ : ℝ} (hε : 0 ≤ ε)
    (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) (hle : x₁ ≤ x₂)
    (hdet : 0 ≤ a - 1 - b * (Real.exp ε - 1)) :
    (1 + (a * x₁ + b) * (Real.exp ε - 1)) / (1 + x₁ * (Real.exp ε - 1)) ≤
      (1 + (a * x₂ + b) * (Real.exp ε - 1)) / (1 + x₂ * (Real.exp ε - 1)) := by
  have hexp : 0 ≤ Real.exp ε - 1 := sub_nonneg.mpr (Real.one_le_exp hε)
  have hden₁ : 0 < (Real.exp ε - 1) * x₁ + 1 := by linarith [mul_nonneg hexp hx₁]
  have hden₂ : 0 < (Real.exp ε - 1) * x₂ + 1 := by linarith [mul_nonneg hexp hx₂]
  have hlf := linearFractionalFn_le_of_det_nonneg (a₁ := a * (Real.exp ε - 1))
    (b₁ := 1 + b * (Real.exp ε - 1)) (a₂ := Real.exp ε - 1) (b₂ := 1)
    (by
      have h : (a * (Real.exp ε - 1)) * 1 - (Real.exp ε - 1) * (1 + b * (Real.exp ε - 1)) =
          (Real.exp ε - 1) * (a - 1 - b * (Real.exp ε - 1)) := by ring
      rw [h]
      exact mul_nonneg hexp hdet)
    (mul_pos hden₁ hden₂) hle
  refine le_trans (le_of_eq ?_) (le_trans hlf (le_of_eq ?_))
  · rw [linearFractionalFn_apply]; congr 1 <;> ring
  · rw [linearFractionalFn_apply]; congr 1 <;> ring

/-- Decreasing monotonicity for affine-numerator linear-fractional functions
$x \mapsto \frac{1 + (a x + b)(e^\varepsilon - 1)}{1 + x(e^\varepsilon - 1)}$. -/
private lemma affineFrac_le_of_nonpos {a b ε x₁ x₂ : ℝ} (hε : 0 ≤ ε)
    (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) (hle : x₁ ≤ x₂)
    (hdet : a - 1 - b * (Real.exp ε - 1) ≤ 0) :
    (1 + (a * x₂ + b) * (Real.exp ε - 1)) / (1 + x₂ * (Real.exp ε - 1)) ≤
      (1 + (a * x₁ + b) * (Real.exp ε - 1)) / (1 + x₁ * (Real.exp ε - 1)) := by
  have hexp : 0 ≤ Real.exp ε - 1 := sub_nonneg.mpr (Real.one_le_exp hε)
  have hden₁ : 0 < (Real.exp ε - 1) * x₁ + 1 := by linarith [mul_nonneg hexp hx₁]
  have hden₂ : 0 < (Real.exp ε - 1) * x₂ + 1 := by linarith [mul_nonneg hexp hx₂]
  have hlf := linearFractionalFn_le_of_det_nonpos (a₁ := a * (Real.exp ε - 1))
    (b₁ := 1 + b * (Real.exp ε - 1)) (a₂ := Real.exp ε - 1) (b₂ := 1)
    (by
      have h : (a * (Real.exp ε - 1)) * 1 - (Real.exp ε - 1) * (1 + b * (Real.exp ε - 1)) =
          (Real.exp ε - 1) * (a - 1 - b * (Real.exp ε - 1)) := by ring
      rw [h]
      exact mul_nonpos_of_nonneg_of_nonpos hexp hdet)
    (mul_pos hden₁ hden₂) hle
  refine le_trans (le_of_eq ?_) (le_trans hlf (le_of_eq ?_))
  · rw [linearFractionalFn_apply]; congr 1 <;> ring
  · rw [linearFractionalFn_apply]; congr 1 <;> ring

/-- Relaxed likelihood-ratio optimization bound: if $G, G'$ are probability distributions on
$\hat{\mathcal{X}}$ satisfying $G_i \le e^\alpha G'_i$ and $G'_i \le e^\gamma G_i$ for all $i$
with $\alpha > 0$, $\gamma > 0$, and $\varepsilon \ge 0$, then for every subset
$S \subseteq \hat{\mathcal{X}}$,
$F(S, G, G', \varepsilon) \le F^\star(\alpha, \gamma, \varepsilon)$. -/
theorem cplObjective_le_alphaGammaObjBound [Fintype XHat] {G G' : XHat → ℝ} {α γ ε : ℝ}
    (hG : IsProbDist G) (hG' : IsProbDist G')
    (hα : 0 < α) (hγ : 0 < γ) (hε : 0 ≤ ε)
    (hupper : ∀ i : XHat, G i ≤ Real.exp α * G' i)
    (hlower : ∀ i : XHat, G' i ≤ Real.exp γ * G i)
    (S : Finset XHat) :
    cplObjective S G G' ε ≤ alphaGammaObjBound α γ ε := by
  classical
  rw [cplObjective_eq_linearFractional hG hG', alphaGammaObjBound_eq_altRep hα hγ]
  let g : ℝ := ∑ i ∈ S, G i
  let g' : ℝ := ∑ i ∈ S, G' i
  let gStar : ℝ := optGPrime α γ 0
  have hg'_nonneg : 0 ≤ g' := hG'.sum_finset_nonneg S
  have hgStar_pos : 0 < gStar := optGPrime_zero_pos hα hγ
  have hexp : 0 ≤ Real.exp ε - 1 := sub_nonneg.mpr (Real.one_le_exp hε)
  have hden_g' : 0 < 1 + g' * (Real.exp ε - 1) := by linarith [mul_nonneg hg'_nonneg hexp]
  have hg_le_alpha : g ≤ Real.exp α * g' := by
    change ∑ i ∈ S, G i ≤ Real.exp α * ∑ i ∈ S, G' i
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ hupper i
  have hg_le_gamma : g ≤ (Real.exp γ - 1 + g') / Real.exp γ := by
    have hcomp : ∑ i ∈ Finset.univ \ S, G' i ≤ Real.exp γ * ∑ i ∈ Finset.univ \ S, G i := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦ hlower i
    have hsumG : ∑ i ∈ Finset.univ \ S, G i = 1 - g := by
      have hs := Finset.sum_sdiff (s₁ := S) (s₂ := Finset.univ) (f := G) (Finset.subset_univ S)
      linarith [hG.sum_eq_one]
    have hsumG' : ∑ i ∈ Finset.univ \ S, G' i = 1 - g' := by
      have hs := Finset.sum_sdiff (s₁ := S) (s₂ := Finset.univ) (f := G') (Finset.subset_univ S)
      linarith [hG'.sum_eq_one]
    rw [hsumG, hsumG'] at hcomp
    rw [le_div_iff₀ (Real.exp_pos γ)]
    linarith
  rcases le_total g' gStar with hle | hge
  · have hstep1 : (1 + (Real.exp ε - 1) * g) / (1 + (Real.exp ε - 1) * g') ≤
        (1 + (Real.exp α * g' + 0) * (Real.exp ε - 1)) / (1 + g' * (Real.exp ε - 1)) := by
      have hden2 : 1 + (Real.exp ε - 1) * g' = 1 + g' * (Real.exp ε - 1) := by ring
      rw [hden2]
      refine div_le_div_of_nonneg_right ?_ hden_g'.le
      nlinarith
    have hdet : 0 ≤ Real.exp α - 1 - 0 * (Real.exp ε - 1) := by
      linarith [Real.one_le_exp hα.le]
    have hstep2 := affineFrac_le_of_nonneg hε hg'_nonneg hgStar_pos.le hle hdet
    refine le_trans hstep1 (le_trans hstep2 (le_of_eq ?_))
    congr 1
    ring
  · have hstep1 : (1 + (Real.exp ε - 1) * g) / (1 + (Real.exp ε - 1) * g') ≤
        (1 + ((1 / Real.exp γ) * g' + (Real.exp γ - 1) / Real.exp γ) * (Real.exp ε - 1)) /
          (1 + g' * (Real.exp ε - 1)) := by
      have hden2 : 1 + (Real.exp ε - 1) * g' = 1 + g' * (Real.exp ε - 1) := by ring
      rw [hden2]
      refine div_le_div_of_nonneg_right ?_ hden_g'.le
      have hmul := mul_le_mul_of_nonneg_left hg_le_gamma hexp
      have hring : (Real.exp ε - 1) * ((Real.exp γ - 1 + g') / Real.exp γ) =
          ((1 / Real.exp γ) * g' + (Real.exp γ - 1) / Real.exp γ) * (Real.exp ε - 1) := by ring
      linarith
    have hdet : 1 / Real.exp γ - 1 - ((Real.exp γ - 1) / Real.exp γ) * (Real.exp ε - 1) ≤ 0 := by
      have hcalc : 1 / Real.exp γ - 1 - ((Real.exp γ - 1) / Real.exp γ) * (Real.exp ε - 1) =
          -(Real.exp ε * (Real.exp γ - 1) / Real.exp γ) := by
        have hγ_ne : Real.exp γ ≠ 0 := (Real.exp_pos γ).ne'
        field_simp [hγ_ne]; ring
      rw [hcalc, neg_nonpos]
      have hγ1 : 0 ≤ Real.exp γ - 1 := sub_nonneg.mpr (Real.one_le_exp hγ.le)
      exact div_nonneg (mul_nonneg (Real.exp_pos ε).le hγ1) (Real.exp_pos γ).le
    have hstep2 := affineFrac_le_of_nonpos hε hgStar_pos.le hg'_nonneg hge hdet
    have hinter :
        (1 / Real.exp γ) * gStar + (Real.exp γ - 1) / Real.exp γ = Real.exp α * gStar := by
      change (1 / Real.exp γ) * optGPrime α γ 0 + (Real.exp γ - 1) / Real.exp γ =
        Real.exp α * optGPrime α γ 0
      rw [optGPrime_apply]
      have hγ_ne : Real.exp γ ≠ 0 := (Real.exp_pos γ).ne'
      have hD_ne : Real.exp (α + γ) - 1 ≠ 0 :=
        sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr (add_pos hα hγ)).ne'
      field_simp [hγ_ne, hD_ne]
      rw [Real.exp_add α γ]
      ring
    refine le_trans hstep1 (le_trans hstep2 (le_of_eq ?_))
    rw [hinter]

/-- Under the hypotheses of `cplObjective_le_alphaGammaObjBound`,
`maxCplObjective G G' ε ≤ alphaGammaObjBound α γ ε`. -/
theorem maxCplObjective_le_alphaGammaObjBound [Fintype XHat] {G G' : XHat → ℝ} {α γ ε : ℝ}
    (hG : IsProbDist G) (hG' : IsProbDist G')
    (hα : 0 < α) (hγ : 0 < γ) (hε : 0 ≤ ε)
    (hupper : ∀ i : XHat, G i ≤ Real.exp α * G' i)
    (hlower : ∀ i : XHat, G' i ≤ Real.exp γ * G i) :
    maxCplObjective G G' ε ≤ alphaGammaObjBound α γ ε :=
  Finset.sup'_le Finset.univ_nonempty _ fun S _ ↦
    cplObjective_le_alphaGammaObjBound hG hG' hα hγ hε hupper hlower S

/-- Under the hypotheses of `cplObjective_le_alphaGammaObjBound`,
`pairwiseCPL G G' ε ≤ alphaGammaCPL α γ ε`. -/
theorem pairwiseCPL_le_alphaGammaCPL [Fintype XHat] {G G' : XHat → ℝ} {α γ ε : ℝ}
    (hG : IsProbDist G) (hG' : IsProbDist G')
    (hα : 0 < α) (hγ : 0 < γ) (hε : 0 ≤ ε)
    (hupper : ∀ i : XHat, G i ≤ Real.exp α * G' i)
    (hlower : ∀ i : XHat, G' i ≤ Real.exp γ * G i) :
    pairwiseCPL G G' ε ≤ alphaGammaCPL α γ ε :=
  Real.log_le_log (maxCplObjective_pos hG hG' ε)
    (maxCplObjective_le_alphaGammaObjBound hG hG' hα hγ hε hupper hlower)

/-- A pair of probability distributions $(G, G')$ on $\hat{\mathcal{X}}$ shares the ratio vector
$Q : \hat{\mathcal{X}} \to \mathbb{R}$ if $G$ and $G'$ are probability distributions and
$G_i = Q_i G'_i$ for all $i \in \hat{\mathcal{X}}$. -/
@[expose]
def IsRatioSharingPair [Fintype XHat] (Q G G' : XHat → ℝ) : Prop :=
  IsProbDist G ∧ IsProbDist G' ∧ ∀ i : XHat, G i = Q i * G' i

/-- Unfolding formula for `IsRatioSharingPair`. -/
lemma isRatioSharingPair_def [Fintype XHat] (Q G G' : XHat → ℝ) :
    IsRatioSharingPair Q G G' =
      (IsProbDist G ∧ IsProbDist G' ∧ ∀ i : XHat, G i = Q i * G' i) := rfl

/-- Defining equivalence for `IsRatioSharingPair`. -/
@[simp, grind =]
lemma isRatioSharingPair_iff [Fintype XHat] {Q G G' : XHat → ℝ} :
    IsRatioSharingPair Q G G' ↔
      IsProbDist G ∧ IsProbDist G' ∧ ∀ i : XHat, G i = Q i * G' i := Iff.rfl

/-- A pair of strictly positive probability distributions $(G, G')$ on $\hat{\mathcal{X}}$ shares
the ratio vector $Q : \hat{\mathcal{X}} \to \mathbb{R}$ if $(G, G')$ is a ratio-sharing pair for $Q$
and $G'_i > 0$ for all $i \in \hat{\mathcal{X}}$. -/
@[expose]
def IsPosRatioSharingPair [Fintype XHat] (Q G G' : XHat → ℝ) : Prop :=
  IsRatioSharingPair Q G G' ∧ ∀ i : XHat, 0 < G' i

/-- Unfolding formula for `IsPosRatioSharingPair`. -/
lemma isPosRatioSharingPair_def [Fintype XHat] (Q G G' : XHat → ℝ) :
    IsPosRatioSharingPair Q G G' =
      (IsRatioSharingPair Q G G' ∧ ∀ i : XHat, 0 < G' i) := rfl

/-- Defining equivalence for `IsPosRatioSharingPair`. -/
@[simp, grind =]
lemma isPosRatioSharingPair_iff [Fintype XHat] {Q G G' : XHat → ℝ} :
    IsPosRatioSharingPair Q G G' ↔
      IsRatioSharingPair Q G G' ∧ ∀ i : XHat, 0 < G' i := Iff.rfl

/-- Any pair of probability distributions $(G, G')$ with $G'_i > 0$ for all $i$ is a positive
ratio-sharing pair for its own elementwise ratio vector `ratioVec G G'`. -/
lemma isPosRatioSharingPair_ratioVec [Fintype XHat] {G G' : XHat → ℝ}
    (hG : IsProbDist G) (hG' : IsProbDist G') (hG'_pos : ∀ i : XHat, 0 < G' i) :
    IsPosRatioSharingPair (ratioVec G G') G G' :=
  ⟨⟨hG, hG', fun i ↦ (div_mul_cancel₀ (G i) (hG'_pos i).ne').symm⟩, hG'_pos⟩

/-- Upper bound for boundary ratio vectors: if $\tilde{Q} : \hat{\mathcal{X}} \to \mathbb{R}$ takes
values in $\{e^\alpha, e^{-\gamma}\}$ with $\alpha > 0$, $\gamma > 0$, and $\varepsilon \ge 0$, then
any pair $(G, G')$ sharing ratio $\tilde{Q}$ satisfies
$F(S, G, G', \varepsilon) \le F^\star(\alpha, \gamma, \varepsilon)$ for all $S$. -/
theorem cplObjective_le_alphaGammaObjBound_of_boundary [Fintype XHat]
    {Qtilde G G' : XHat → ℝ} {α γ ε : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hε : 0 ≤ ε)
    (hQtilde : ∀ i : XHat, Qtilde i = Real.exp α ∨ Qtilde i = Real.exp (-γ))
    (hpair : IsRatioSharingPair Qtilde G G') (S : Finset XHat) :
    cplObjective S G G' ε ≤ alphaGammaObjBound α γ ε := by
  rcases hpair with ⟨hG, hG', hratio⟩
  refine cplObjective_le_alphaGammaObjBound hG hG' hα hγ hε ?_ ?_ S
  · intro i
    rw [hratio i]
    rcases hQtilde i with h1 | h2
    · rw [h1]
    · rw [h2]
      have hle : Real.exp (-γ) ≤ Real.exp α :=
        Real.exp_le_exp.mpr (by linarith)
      exact mul_le_mul_of_nonneg_right hle (hG'.nonneg i)
  · intro i
    rw [hratio i]
    rcases hQtilde i with h1 | h2
    · rw [h1]
      have hle : (1 : ℝ) ≤ Real.exp γ * Real.exp α := by
        rw [← Real.exp_add]
        exact Real.one_le_exp (by linarith)
      calc
        G' i = 1 * G' i := (one_mul _).symm
        _ ≤ (Real.exp γ * Real.exp α) * G' i :=
          mul_le_mul_of_nonneg_right hle (hG'.nonneg i)
        _ = Real.exp γ * (Real.exp α * G' i) := by ring
    · rw [h2, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

/-- For any boundary ratio vector $\tilde{Q} : \hat{\mathcal{X}} \to \{e^\alpha, e^{-\gamma}\}$
with $\alpha > 0$ and $\gamma > 0$, and any pair $(G, G')$ sharing ratio $\tilde{Q}$, the subset sum
of $G'$ over the upper level set $S = \{i \mid \tilde{Q}_i = e^\alpha\}$ equals
`optGPrime α γ 0`. -/
theorem sum_filter_right_eq_optGPrime_of_boundary [Fintype XHat]
    {Qtilde G G' : XHat → ℝ} {α γ : ℝ} [DecidablePred fun i : XHat ↦ Qtilde i = Real.exp α]
    (hα : 0 < α) (hγ : 0 < γ)
    (hQtilde : ∀ i : XHat, Qtilde i = Real.exp α ∨ Qtilde i = Real.exp (-γ))
    (hpair : IsRatioSharingPair Qtilde G G') :
    ∑ i ∈ Finset.univ.filter (fun i : XHat ↦ Qtilde i = Real.exp α), G' i =
      optGPrime α γ 0 := by
  classical
  rcases hpair with ⟨hG, hG', hratio⟩
  let S : Finset XHat := Finset.univ.filter fun i : XHat ↦ Qtilde i = Real.exp α
  have hsumS : ∑ i ∈ S, G i = Real.exp α * ∑ i ∈ S, G' i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hQi : Qtilde i = Real.exp α := (Finset.mem_filter.mp hi).2
    rw [hratio i, hQi]
  have hsumSc : ∑ i ∈ Finset.univ \ S, G i =
      Real.exp (-γ) * ∑ i ∈ Finset.univ \ S, G' i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hnot : Qtilde i ≠ Real.exp α := by
      have hi' := (Finset.mem_sdiff.mp hi).2
      simpa [S] using hi'
    rcases hQtilde i with h1 | h2
    · exact False.elim (hnot h1)
    · rw [hratio i, h2]
  have hG_split : (∑ i ∈ Finset.univ \ S, G i) + ∑ i ∈ S, G i = 1 := by
    rw [Finset.sum_sdiff (Finset.subset_univ S), hG.sum_eq_one]
  have hG'_split : (∑ i ∈ Finset.univ \ S, G' i) + ∑ i ∈ S, G' i = 1 := by
    rw [Finset.sum_sdiff (Finset.subset_univ S), hG'.sum_eq_one]
  have hrel : (1 - Real.exp α * ∑ i ∈ S, G' i) * Real.exp γ = 1 - ∑ i ∈ S, G' i := by
    have h1 : 1 - Real.exp α * ∑ i ∈ S, G' i =
        Real.exp (-γ) * (1 - ∑ i ∈ S, G' i) := by
      have hG_S : ∑ i ∈ S, G i = Real.exp α * ∑ i ∈ S, G' i := hsumS
      have hG'_Sc : ∑ i ∈ Finset.univ \ S, G' i = 1 - ∑ i ∈ S, G' i := by linarith
      have hG_Sc : ∑ i ∈ Finset.univ \ S, G i = 1 - Real.exp α * ∑ i ∈ S, G' i := by linarith
      rw [← hG_Sc, hsumSc, hG'_Sc]
    calc
      (1 - Real.exp α * ∑ i ∈ S, G' i) * Real.exp γ =
          Real.exp (-γ) * (1 - ∑ i ∈ S, G' i) * Real.exp γ := by rw [h1]
      _ = (Real.exp (-γ) * Real.exp γ) * (1 - ∑ i ∈ S, G' i) := by ring
      _ = 1 - ∑ i ∈ S, G' i := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have hD_pos : 0 < Real.exp (α + γ) - 1 := by
    linarith [Real.one_lt_exp_iff.mpr (add_pos hα hγ)]
  rw [optGPrime_apply, eq_div_iff hD_pos.ne']
  rw [Real.exp_add α γ]
  linarith

/-- Under the hypotheses of `sum_filter_right_eq_optGPrime_of_boundary`, the subset sum of $G$ over
$S = \{i \mid \tilde{Q}_i = e^\alpha\}$ equals $e^\alpha \mathrm{optGPrime}(\alpha, \gamma, 0)$. -/
theorem sum_filter_left_eq_exp_mul_optGPrime_of_boundary [Fintype XHat]
    {Qtilde G G' : XHat → ℝ} {α γ : ℝ} [DecidablePred fun i : XHat ↦ Qtilde i = Real.exp α]
    (hα : 0 < α) (hγ : 0 < γ)
    (hQtilde : ∀ i : XHat, Qtilde i = Real.exp α ∨ Qtilde i = Real.exp (-γ))
    (hpair : IsRatioSharingPair Qtilde G G') :
    ∑ i ∈ Finset.univ.filter (fun i : XHat ↦ Qtilde i = Real.exp α), G i =
      Real.exp α * optGPrime α γ 0 := by
  rcases hpair with ⟨hG, hG', hratio⟩
  have hsumS :
      ∑ i ∈ Finset.univ.filter (fun i : XHat ↦ Qtilde i = Real.exp α), G i =
        Real.exp α *
          ∑ i ∈ Finset.univ.filter (fun i : XHat ↦ Qtilde i = Real.exp α), G' i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hQi : Qtilde i = Real.exp α := (Finset.mem_filter.mp hi).2
    rw [hratio i, hQi]
  rw [hsumS, sum_filter_right_eq_optGPrime_of_boundary hα hγ hQtilde ⟨hG, hG', hratio⟩]

/-- Exact attainment on boundary ratio vectors: for any boundary ratio vector
$\tilde{Q} : \hat{\mathcal{X}} \to \{e^\alpha, e^{-\gamma}\}$ with $\alpha > 0$ and $\gamma > 0$,
and any pair $(G, G')$ sharing ratio $\tilde{Q}$, evaluating `cplObjective` on
$S = \{i \mid \tilde{Q}_i = e^\alpha\}$ yields `alphaGammaObjBound α γ ε`. -/
theorem cplObjective_filter_eq_alphaGammaObjBound_of_boundary [Fintype XHat]
    {Qtilde G G' : XHat → ℝ} {α γ ε : ℝ} [DecidablePred fun i : XHat ↦ Qtilde i = Real.exp α]
    (hα : 0 < α) (hγ : 0 < γ)
    (hQtilde : ∀ i : XHat, Qtilde i = Real.exp α ∨ Qtilde i = Real.exp (-γ))
    (hpair : IsRatioSharingPair Qtilde G G') :
    cplObjective (Finset.univ.filter fun i : XHat ↦ Qtilde i = Real.exp α) G G' ε =
      alphaGammaObjBound α γ ε := by
  rw [cplObjective_eq_linearFractional hpair.1 hpair.2.1,
    sum_filter_left_eq_exp_mul_optGPrime_of_boundary hα hγ hQtilde hpair,
    sum_filter_right_eq_optGPrime_of_boundary hα hγ hQtilde hpair,
    alphaGammaObjBound_eq_altRep hα hγ]
  congr 1 <;> ring

/-- For any boundary ratio vector $\tilde{Q} : \hat{\mathcal{X}} \to \{e^\alpha, e^{-\gamma}\}$
with $\alpha > 0$, $\gamma > 0$, and $\varepsilon \ge 0$, every pair $(G, G')$ sharing ratio
$\tilde{Q}$ has `maxCplObjective G G' ε = alphaGammaObjBound α γ ε`. -/
theorem maxCplObjective_eq_alphaGammaObjBound_of_boundary [Fintype XHat]
    {Qtilde G G' : XHat → ℝ} {α γ ε : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hε : 0 ≤ ε)
    (hQtilde : ∀ i : XHat, Qtilde i = Real.exp α ∨ Qtilde i = Real.exp (-γ))
    (hpair : IsRatioSharingPair Qtilde G G') :
    maxCplObjective G G' ε = alphaGammaObjBound α γ ε := by
  classical
  apply le_antisymm
  · exact Finset.sup'_le Finset.univ_nonempty _ fun S _ ↦
      cplObjective_le_alphaGammaObjBound_of_boundary hα hγ hε hQtilde hpair S
  · calc
      alphaGammaObjBound α γ ε =
          cplObjective (Finset.univ.filter fun i : XHat ↦ Qtilde i = Real.exp α) G G' ε :=
        (cplObjective_filter_eq_alphaGammaObjBound_of_boundary hα hγ hQtilde hpair).symm
      _ ≤ maxCplObjective G G' ε := le_maxCplObjective _ G G' ε

/-- For any boundary ratio vector $\tilde{Q} : \hat{\mathcal{X}} \to \{e^\alpha, e^{-\gamma}\}$
with $\alpha > 0$, $\gamma > 0$, and $\varepsilon \ge 0$, every pair $(G, G')$ sharing ratio
$\tilde{Q}$ has `pairwiseCPL G G' ε = alphaGammaCPL α γ ε`. -/
theorem pairwiseCPL_eq_alphaGammaCPL_of_boundary [Fintype XHat]
    {Qtilde G G' : XHat → ℝ} {α γ ε : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hε : 0 ≤ ε)
    (hQtilde : ∀ i : XHat, Qtilde i = Real.exp α ∨ Qtilde i = Real.exp (-γ))
    (hpair : IsRatioSharingPair Qtilde G G') :
    pairwiseCPL G G' ε = alphaGammaCPL α γ ε := by
  rw [pairwiseCPL_apply, maxCplObjective_eq_alphaGammaObjBound_of_boundary hα hγ hε hQtilde hpair,
    alphaGammaCPL_apply]

/-- Algebraic identity $e^\alpha \mathrm{optGPrime}(\alpha, \gamma, 0) +
e^{-\gamma}(1 - \mathrm{optGPrime}(\alpha, \gamma, 0)) = 1$ for $\alpha + \gamma \ne 0$. -/
private lemma exp_mul_optGPrime_zero_add_exp_neg_mul_sub_eq_one {α γ : ℝ} (hαγ : α + γ ≠ 0) :
    Real.exp α * optGPrime α γ 0 + Real.exp (-γ) * (1 - optGPrime α γ 0) = 1 := by
  rw [optGPrime_apply]
  have hD : Real.exp (α + γ) - 1 ≠ 0 := by
    simp [sub_eq_zero, hαγ]
  have hγ : Real.exp γ ≠ 0 := (Real.exp_pos γ).ne'
  rw [Real.exp_neg]
  field_simp [hD, hγ]
  rw [Real.exp_add α γ]
  ring

/-- Existence of a strictly positive ratio-sharing pair $(G, G')$ for any boundary ratio vector
$\tilde{Q} : \hat{\mathcal{X}} \to \{e^\alpha, e^{-\gamma}\}$ that attains both $e^\alpha$ and
$e^{-\gamma}$ with $\alpha > 0$ and $\gamma > 0$. -/
theorem exists_isPosRatioSharingPair_of_boundary [Fintype XHat]
    {Qtilde : XHat → ℝ} {α γ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ)
    (hQtilde : ∀ i : XHat, Qtilde i = Real.exp α ∨ Qtilde i = Real.exp (-γ))
    (hmax : ∃ i : XHat, Qtilde i = Real.exp α)
    (hmin : ∃ i : XHat, Qtilde i = Real.exp (-γ)) :
    ∃ G G' : XHat → ℝ, IsPosRatioSharingPair Qtilde G G' := by
  classical
  let S : Finset XHat := Finset.univ.filter fun i : XHat ↦ Qtilde i = Real.exp α
  let Sc : Finset XHat := Finset.univ \ S
  have hS_ne : S.Nonempty := by
    rcases hmax with ⟨i₁, hi₁⟩
    exact ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_univ i₁, hi₁⟩⟩
  have hSc_ne : Sc.Nonempty := by
    rcases hmin with ⟨i₂, hi₂⟩
    refine ⟨i₂, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i₂, ?_⟩⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hi₂]
    exact (Real.exp_lt_exp.mpr (by linarith : -γ < α)).ne
  have hS_card_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS_ne.card_pos
  have hSc_card_pos : (0 : ℝ) < Sc.card := Nat.cast_pos.mpr hSc_ne.card_pos
  let gStar : ℝ := optGPrime α γ 0
  have hgStar_pos : 0 < gStar := optGPrime_zero_pos hα hγ
  have hgStar_lt : gStar < 1 := optGPrime_zero_lt_one hα hγ
  let G' : XHat → ℝ := fun i ↦ if i ∈ S then gStar / S.card else (1 - gStar) / Sc.card
  let G : XHat → ℝ := fun i ↦ Qtilde i * G' i
  have hG'_pos : ∀ i : XHat, 0 < G' i := by
    intro i
    dsimp [G']
    split_ifs
    · exact div_pos hgStar_pos hS_card_pos
    · exact div_pos (sub_pos.mpr hgStar_lt) hSc_card_pos
  have hQ_pos : ∀ i : XHat, 0 < Qtilde i := by
    intro i
    rcases hQtilde i with h1 | h2
    · rw [h1]; exact Real.exp_pos α
    · rw [h2]; exact Real.exp_pos (-γ)
  have hG_pos : ∀ i : XHat, 0 < G i := fun i ↦ mul_pos (hQ_pos i) (hG'_pos i)
  have hsumS_G' : ∑ i ∈ S, G' i = gStar := by
    have h1 : ∑ i ∈ S, G' i = ∑ _i ∈ S, (gStar / S.card) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp [G', hi]
    rw [h1, Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hS_card_pos.ne']
  have hsumSc_G' : ∑ i ∈ Sc, G' i = 1 - gStar := by
    have h1 : ∑ i ∈ Sc, G' i = ∑ _i ∈ Sc, ((1 - gStar) / Sc.card) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hiS : i ∉ S := (Finset.mem_sdiff.mp hi).2
      simp [G', hiS]
    rw [h1, Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hSc_card_pos.ne']
  have hG'_prob : IsProbDist G' := by
    rw [isProbDist_iff]
    refine ⟨fun i ↦ (hG'_pos i).le, ?_⟩
    rw [← Finset.sum_sdiff (Finset.subset_univ S)]
    change (∑ i ∈ Sc, G' i) + ∑ i ∈ S, G' i = 1
    rw [hsumSc_G', hsumS_G', sub_add_cancel]
  have hG_prob : IsProbDist G := by
    rw [isProbDist_iff]
    refine ⟨fun i ↦ (hG_pos i).le, ?_⟩
    rw [← Finset.sum_sdiff (Finset.subset_univ S)]
    have h1 : ∑ i ∈ S, G i = Real.exp α * ∑ i ∈ S, G' i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hQi : Qtilde i = Real.exp α := (Finset.mem_filter.mp hi).2
      dsimp [G]
      rw [hQi]
    have h2 : ∑ i ∈ Sc, G i = Real.exp (-γ) * ∑ i ∈ Sc, G' i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hnot : Qtilde i ≠ Real.exp α := by
        have hiS : i ∉ S := (Finset.mem_sdiff.mp hi).2
        simpa [S] using hiS
      rcases hQtilde i with hQi | hQi
      · exact False.elim (hnot hQi)
      · dsimp [G]
        rw [hQi]
    change (∑ i ∈ Sc, G i) + ∑ i ∈ S, G i = 1
    rw [h1, h2, hsumS_G', hsumSc_G', add_comm]
    exact exp_mul_optGPrime_zero_add_exp_neg_mul_sub_eq_one (add_pos hα hγ).ne'
  exact ⟨G, G', ⟨⟨hG_prob, hG'_prob, fun _ ↦ rfl⟩, hG'_pos⟩⟩

/-- Two-point boundary ratio-sharing construction: for any ratio vector
$Q : \hat{\mathcal{X}} \to \mathbb{R}$ attaining $Q_{i_{\max}} = e^\alpha$ and
$Q_{i_{\min}} = e^{-\gamma}$ with $\alpha > 0$ and $\gamma > 0$, there exists a probability
distribution pair $(G^\star, G'^\star)$ supported on $\{i_{\max}, i_{\min}\}$ that shares ratio $Q$
and attains `cplObjective {i_max} G^\star G'^\star ε = alphaGammaObjBound α γ ε`. -/
theorem exists_twoPoint_isRatioSharingPair [Fintype XHat]
    {Q : XHat → ℝ} {α γ : ℝ} {iMax iMin : XHat}
    (hα : 0 < α) (hγ : 0 < γ)
    (hiMax : Q iMax = Real.exp α) (hiMin : Q iMin = Real.exp (-γ)) :
    ∃ G G' : XHat → ℝ,
      IsRatioSharingPair Q G G' ∧
      (∀ ε : ℝ, cplObjective {iMax} G G' ε = alphaGammaObjBound α γ ε) := by
  classical
  have hne : iMax ≠ iMin := by
    intro h
    have h1 : Real.exp α = Real.exp (-γ) := by rw [← hiMax, ← hiMin, h]
    have h2 : -γ < α := by linarith
    exact (Real.exp_lt_exp.mpr h2).ne' h1
  let gStar : ℝ := optGPrime α γ 0
  have hgStar_pos : 0 < gStar := optGPrime_zero_pos hα hγ
  have hgStar_lt : gStar < 1 := optGPrime_zero_lt_one hα hγ
  let G' : XHat → ℝ := fun i ↦
    if i = iMax then gStar else if i = iMin then 1 - gStar else 0
  let G : XHat → ℝ := fun i ↦ Q i * G' i
  have hG'_nonneg : ∀ i : XHat, 0 ≤ G' i := by
    intro i
    dsimp [G']
    split_ifs
    · exact hgStar_pos.le
    · exact (sub_pos.mpr hgStar_lt).le
    · exact le_rfl
  have hG_nonneg : ∀ i : XHat, 0 ≤ G i := by
    intro i
    dsimp [G, G']
    split_ifs with h1 h2
    · rw [h1, hiMax]
      exact mul_nonneg (Real.exp_pos α).le hgStar_pos.le
    · rw [h2, hiMin]
      exact mul_nonneg (Real.exp_pos (-γ)).le (sub_pos.mpr hgStar_lt).le
    · simp
  have hG'_sum : ∑ i : XHat, G' i = 1 := by
    have hsub : ({iMax, iMin} : Finset XHat) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_pair hne]
      simp [G', Ne.symm hne]
    · intro i _ hi
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      simp [G', hi.1, hi.2]
  have hG_sum : ∑ i : XHat, G i = 1 := by
    have hsub : ({iMax, iMin} : Finset XHat) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_pair hne]
      simp only [G, G', ↓reduceIte, hiMax, Ne.symm hne, hiMin]
      exact exp_mul_optGPrime_zero_add_exp_neg_mul_sub_eq_one (add_pos hα hγ).ne'
    · intro i _ hi
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      simp [G, G', hi.1, hi.2]
  have hG'_prob : IsProbDist G' := isProbDist_iff.mpr ⟨hG'_nonneg, hG'_sum⟩
  have hG_prob : IsProbDist G := isProbDist_iff.mpr ⟨hG_nonneg, hG_sum⟩
  refine ⟨G, G', ⟨hG_prob, hG'_prob, fun _ ↦ rfl⟩, fun ε ↦ ?_⟩
  rw [cplObjective_eq_linearFractional hG_prob hG'_prob,
    Finset.sum_singleton, Finset.sum_singleton, alphaGammaObjBound_eq_altRep hα hγ]
  simp only [G, G', ↓reduceIte, hiMax]
  congr 1 <;> ring

/-- On any nonempty finite alphabet $\hat{\mathcal{X}}$, there exists an index $i_{\max}$ where
$G_{i_{\max}} / G'_{i_{\max}} = e^{\mathrm{sparseAlphaParam}(G, G')}$, provided the maximum ratio is
positive. -/
lemma exists_ratioVec_eq_exp_sparseAlphaParam [Fintype XHat] [Nonempty XHat]
    {G G' : XHat → ℝ} (hpos : ∃ j : XHat, 0 < G j ∧ 0 < G' j) :
    ∃ iMax : XHat, ratioVec G G' iMax = Real.exp (sparseAlphaParam G G') := by
  obtain ⟨j, hGj, hG'j⟩ := hpos
  obtain ⟨iMax, _, hiMax⟩ :=
    Finset.exists_mem_eq_sup' (s := (Finset.univ : Finset XHat)) Finset.univ_nonempty
      (fun i ↦ G i / G' i)
  have hsup_pos : 0 < (Finset.univ : Finset XHat).sup' Finset.univ_nonempty
      (fun i ↦ G i / G' i) :=
    lt_of_lt_of_le (div_pos hGj hG'j)
      (Finset.le_sup' (f := fun i ↦ G i / G' i) (Finset.mem_univ j))
  refine ⟨iMax, ?_⟩
  rw [ratioVec_apply, sparseAlphaParam_apply, Real.exp_log hsup_pos, hiMax]

/-- On any nonempty finite alphabet $\hat{\mathcal{X}}$ and positive vectors $G, G'$, there exists
an index $i_{\min}$ where $G_{i_{\min}} / G'_{i_{\min}} = e^{-\mathrm{sparseGammaParam}(G, G')}$. -/
lemma exists_ratioVec_eq_exp_neg_sparseGammaParam [Fintype XHat] [Nonempty XHat]
    {G G' : XHat → ℝ} (hG_pos : ∀ i : XHat, 0 < G i) (hG'_pos : ∀ i : XHat, 0 < G' i) :
    ∃ iMin : XHat, ratioVec G G' iMin = Real.exp (-sparseGammaParam G G') := by
  obtain ⟨iMin, _, hiMin⟩ :=
    Finset.exists_mem_eq_sup' (s := (Finset.univ : Finset XHat)) Finset.univ_nonempty
      (fun i ↦ G' i / G i)
  have hsup_pos : 0 < (Finset.univ : Finset XHat).sup' Finset.univ_nonempty
      (fun i ↦ G' i / G i) :=
    lt_of_lt_of_le (div_pos (hG'_pos iMin) (hG_pos iMin))
      (Finset.le_sup' (f := fun i ↦ G' i / G i) (Finset.mem_univ iMin))
  refine ⟨iMin, ?_⟩
  rw [ratioVec_apply, Real.exp_neg, sparseGammaParam_apply, Real.exp_log hsup_pos, hiMin, inv_div]

/-- For positive vectors $G, G'$, every coordinate of `ratioVec G G'` satisfies
$e^{-\mathrm{sparseGammaParam}(G, G')} \le Q_i \le e^{\mathrm{sparseAlphaParam}(G, G')}$. -/
lemma exp_neg_sparseGammaParam_le_ratioVec_and_le_exp_sparseAlphaParam
    [Fintype XHat] [Nonempty XHat] {G G' : XHat → ℝ}
    (hG_pos : ∀ i : XHat, 0 < G i) (hG'_pos : ∀ i : XHat, 0 < G' i) (i : XHat) :
    Real.exp (-sparseGammaParam G G') ≤ ratioVec G G' i ∧
      ratioVec G G' i ≤ Real.exp (sparseAlphaParam G G') := by
  have hα_pos : 0 < (Finset.univ : Finset XHat).sup' Finset.univ_nonempty
      (fun k ↦ G k / G' k) :=
    lt_of_lt_of_le (div_pos (hG_pos i) (hG'_pos i))
      (Finset.le_sup' (f := fun k ↦ G k / G' k) (Finset.mem_univ i))
  have hγ_pos : 0 < (Finset.univ : Finset XHat).sup' Finset.univ_nonempty
      (fun k ↦ G' k / G k) :=
    lt_of_lt_of_le (div_pos (hG'_pos i) (hG_pos i))
      (Finset.le_sup' (f := fun k ↦ G' k / G k) (Finset.mem_univ i))
  constructor
  · rw [Real.exp_neg, sparseGammaParam_apply, Real.exp_log hγ_pos, ratioVec_apply,
      inv_le_iff_one_le_mul₀' hγ_pos]
    have hle : G' i / G i ≤ (Finset.univ : Finset XHat).sup' Finset.univ_nonempty
        (fun k ↦ G' k / G k) :=
      Finset.le_sup' (f := fun k ↦ G' k / G k) (Finset.mem_univ i)
    have hmul := mul_le_mul_of_nonneg_right hle (div_pos (hG_pos i) (hG'_pos i)).le
    have h1 : (G' i / G i) * (G i / G' i) = 1 := by
      field_simp [(hG_pos i).ne', (hG'_pos i).ne']
    linarith
  · rw [sparseAlphaParam_apply, Real.exp_log hα_pos, ratioVec_apply]
    exact Finset.le_sup' (f := fun k ↦ G k / G' k) (Finset.mem_univ i)

/-- For distinct positive probability distributions $G, G'$ on a nonempty finite alphabet,
`0 < sparseAlphaParam G G'`. -/
theorem sparseAlphaParam_pos_of_ne [Fintype XHat] [Nonempty XHat] {G G' : XHat → ℝ}
    (hG : IsProbDist G) (hG' : IsProbDist G') (hG'_pos : ∀ i : XHat, 0 < G' i)
    (hne : G ≠ G') :
    0 < sparseAlphaParam G G' := by
  rw [sparseAlphaParam_apply]
  apply Real.log_pos
  by_contra hnot
  push Not at hnot
  have hle : ∀ i : XHat, G i ≤ G' i := by
    intro i
    have h1 : G i / G' i ≤ 1 :=
      le_trans (Finset.le_sup' (f := fun k ↦ G k / G' k) (Finset.mem_univ i)) hnot
    have h2 := (div_le_iff₀ (hG'_pos i)).mp h1
    linarith
  have heq : ∀ i ∈ (Finset.univ : Finset XHat), G i = G' i := by
    rw [← Finset.sum_eq_sum_iff_of_le (fun i _ ↦ hle i)]
    rw [hG.sum_eq_one, hG'.sum_eq_one]
  exact hne (funext fun i ↦ heq i (Finset.mem_univ i))

/-- For distinct positive probability distributions $G, G'$ on a nonempty finite alphabet,
`0 < sparseGammaParam G G'`. -/
theorem sparseGammaParam_pos_of_ne [Fintype XHat] [Nonempty XHat] {G G' : XHat → ℝ}
    (hG : IsProbDist G) (hG' : IsProbDist G') (hG_pos : ∀ i : XHat, 0 < G i)
    (hne : G ≠ G') :
    0 < sparseGammaParam G G' := by
  rw [sparseGammaParam_eq_sparseAlphaParam_swap]
  exact sparseAlphaParam_pos_of_ne hG' hG hG_pos hne.symm

/-- For positive probability distributions $G, G'$, `sparseGammaParam G G'` equals
$-\ln \min_{i \in \hat{\mathcal{X}}} (G_i / G'_i)$. -/
theorem sparseGammaParam_eq_neg_log_inf_ratio [Fintype XHat] [Nonempty XHat]
    {G G' : XHat → ℝ} (hG_pos : ∀ i : XHat, 0 < G i) (hG'_pos : ∀ i : XHat, 0 < G' i) :
    sparseGammaParam G G' =
      -Real.log ((Finset.univ : Finset XHat).inf' Finset.univ_nonempty (ratioVec G G')) := by
  rw [sparseGammaParam_apply, ← Real.log_inv]
  congr 1
  obtain ⟨iMin, _, hiMin⟩ :=
    Finset.exists_mem_eq_inf' (s := (Finset.univ : Finset XHat)) Finset.univ_nonempty
      (ratioVec G G')
  have hinf_pos : 0 < (Finset.univ : Finset XHat).inf' Finset.univ_nonempty (ratioVec G G') := by
    rw [hiMin, ratioVec_apply]
    exact div_pos (hG_pos iMin) (hG'_pos iMin)
  apply le_antisymm
  · refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
    have hle : (Finset.univ : Finset XHat).inf' Finset.univ_nonempty (ratioVec G G') ≤
        G i / G' i :=
      Finset.inf'_le (ratioVec G G') (Finset.mem_univ i)
    rw [← inv_div]
    exact inv_anti₀ hinf_pos hle
  · rw [hiMin, ratioVec_apply, inv_div]
    exact Finset.le_sup' (f := fun i ↦ G' i / G i) (Finset.mem_univ iMin)

/-- On a 2-element alphabet (`Fintype.card XHat = 2`), the ratio vector `ratioVec G0 G0'` of any
two positive vectors $G_0, G'_0$ with $\alpha = \mathrm{sparseAlphaParam}(G_0, G'_0) > 0$ and
$\gamma = \mathrm{sparseGammaParam}(G_0, G'_0) > 0$ takes values exclusively in
$\{e^\alpha, e^{-\gamma}\}$. -/
theorem boundary_ratioVec_of_card_two [Fintype XHat] [Nonempty XHat]
    (hcard : Fintype.card XHat = 2) {G0 G0' : XHat → ℝ}
    (hG0_pos : ∀ i : XHat, 0 < G0 i) (hG0'_pos : ∀ i : XHat, 0 < G0' i)
    (hα : 0 < sparseAlphaParam G0 G0') (hγ : 0 < sparseGammaParam G0 G0') :
    ∀ i : XHat,
      ratioVec G0 G0' i = Real.exp (sparseAlphaParam G0 G0') ∨
        ratioVec G0 G0' i = Real.exp (-sparseGammaParam G0 G0') := by
  classical
  obtain ⟨x₀⟩ := ‹Nonempty XHat›
  obtain ⟨iMax, hiMax⟩ :=
    exists_ratioVec_eq_exp_sparseAlphaParam ⟨x₀, hG0_pos x₀, hG0'_pos x₀⟩
  obtain ⟨iMin, hiMin⟩ :=
    exists_ratioVec_eq_exp_neg_sparseGammaParam hG0_pos hG0'_pos
  have hne : iMax ≠ iMin := by
    intro h
    have h1 : Real.exp (sparseAlphaParam G0 G0') = Real.exp (-sparseGammaParam G0 G0') := by
      rw [← hiMax, ← hiMin, h]
    exact (Real.exp_lt_exp.mpr (by linarith : -sparseGammaParam G0 G0' <
      sparseAlphaParam G0 G0')).ne' h1
  have huniv : ({iMax, iMin} : Finset XHat) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_pair hne, hcard]
  intro i
  have hi : i ∈ ({iMax, iMin} : Finset XHat) := by
    rw [huniv]
    exact Finset.mem_univ i
  rcases Finset.mem_insert.mp hi with rfl | hi2
  · exact Or.inl hiMax
  · rw [Finset.mem_singleton.mp hi2]
    exact Or.inr hiMin

/-- Two-element alphabet exact reduction ($b = 2$): when `Fintype.card XHat = 2`, for any positive
probability distributions $G_0, G'_0$ with $\alpha = \mathrm{sparseAlphaParam}(G_0, G'_0) > 0$,
$\gamma = \mathrm{sparseGammaParam}(G_0, G'_0) > 0$, and $\varepsilon \ge 0$, every pair $(G, G')$
sharing ratio `ratioVec G0 G0'` has
`maxCplObjective G G' ε = alphaGammaObjBound α γ ε`. -/
theorem maxCplObjective_eq_alphaGammaObjBound_of_card_two [Fintype XHat] [Nonempty XHat]
    (hcard : Fintype.card XHat = 2) {G0 G0' G G' : XHat → ℝ} {ε : ℝ}
    (hG0_pos : ∀ i : XHat, 0 < G0 i) (hG0'_pos : ∀ i : XHat, 0 < G0' i)
    (hα : 0 < sparseAlphaParam G0 G0') (hγ : 0 < sparseGammaParam G0 G0') (hε : 0 ≤ ε)
    (hpair : IsRatioSharingPair (ratioVec G0 G0') G G') :
    maxCplObjective G G' ε =
      alphaGammaObjBound (sparseAlphaParam G0 G0') (sparseGammaParam G0 G0') ε :=
  maxCplObjective_eq_alphaGammaObjBound_of_boundary hα hγ hε
    (boundary_ratioVec_of_card_two hcard hG0_pos hG0'_pos hα hγ) hpair

/-- Two-element alphabet exact CPL reduction ($b = 2$): when `Fintype.card XHat = 2`, for any
positive probability distributions $G_0, G'_0$ with
$\alpha = \mathrm{sparseAlphaParam}(G_0, G'_0) > 0$,
$\gamma = \mathrm{sparseGammaParam}(G_0, G'_0) > 0$, and $\varepsilon \ge 0$, every pair $(G, G')$
sharing ratio `ratioVec G0 G0'` has
`pairwiseCPL G G' ε = alphaGammaCPL α γ ε`. -/
theorem pairwiseCPL_eq_alphaGammaCPL_of_card_two [Fintype XHat] [Nonempty XHat]
    (hcard : Fintype.card XHat = 2) {G0 G0' G G' : XHat → ℝ} {ε : ℝ}
    (hG0_pos : ∀ i : XHat, 0 < G0 i) (hG0'_pos : ∀ i : XHat, 0 < G0' i)
    (hα : 0 < sparseAlphaParam G0 G0') (hγ : 0 < sparseGammaParam G0 G0') (hε : 0 ≤ ε)
    (hpair : IsRatioSharingPair (ratioVec G0 G0') G G') :
    pairwiseCPL G G' ε =
      alphaGammaCPL (sparseAlphaParam G0 G0') (sparseGammaParam G0 G0') ε :=
  pairwiseCPL_eq_alphaGammaCPL_of_boundary hα hγ hε
    (boundary_ratioVec_of_card_two hcard hG0_pos hG0'_pos hα hγ) hpair

/-- Upper bound of the ratio-approximation theorem: for any positive vectors $G_0, G'_0$ with
$\alpha = \mathrm{sparseAlphaParam}(G_0, G'_0) > 0$,
$\gamma = \mathrm{sparseGammaParam}(G_0, G'_0) > 0$, and $\varepsilon \ge 0$, every pair $(G, G')$
sharing ratio `ratioVec G0 G0'` satisfies
`pairwiseCPL G G' ε ≤ alphaGammaCPL α γ ε`. -/
theorem pairwiseCPL_le_alphaGammaCPL_of_isRatioSharingPair [Fintype XHat] [Nonempty XHat]
    {G0 G0' G G' : XHat → ℝ} {ε : ℝ}
    (hG0_pos : ∀ i : XHat, 0 < G0 i) (hG0'_pos : ∀ i : XHat, 0 < G0' i)
    (hα : 0 < sparseAlphaParam G0 G0') (hγ : 0 < sparseGammaParam G0 G0') (hε : 0 ≤ ε)
    (hpair : IsRatioSharingPair (ratioVec G0 G0') G G') :
    pairwiseCPL G G' ε ≤
      alphaGammaCPL (sparseAlphaParam G0 G0') (sparseGammaParam G0 G0') ε := by
  rcases hpair with ⟨hG, hG', hratio⟩
  refine pairwiseCPL_le_alphaGammaCPL hG hG' hα hγ hε ?_ ?_
  · intro i
    rw [hratio i]
    have h := (exp_neg_sparseGammaParam_le_ratioVec_and_le_exp_sparseAlphaParam
      hG0_pos hG0'_pos i).2
    exact mul_le_mul_of_nonneg_right h (hG'.nonneg i)
  · intro i
    rw [hratio i]
    have h := (exp_neg_sparseGammaParam_le_ratioVec_and_le_exp_sparseAlphaParam
      hG0_pos hG0'_pos i).1
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h (Real.exp_pos (sparseGammaParam G0 G0')).le)
      (hG'.nonneg i)
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hmul
    linarith

/-- Attainment of `alphaGammaCPL` in $\mathcal{H}(Q)$: for any positive vectors $G_0, G'_0$ with
$\alpha = \mathrm{sparseAlphaParam}(G_0, G'_0) > 0$,
$\gamma = \mathrm{sparseGammaParam}(G_0, G'_0) > 0$, and $\varepsilon \ge 0$, there exists a
probability distribution pair $(G^\star, G'^\star)$ sharing ratio `ratioVec G0 G0'` such that
`pairwiseCPL G^\star G'^\star ε = alphaGammaCPL α γ ε`. -/
theorem exists_isRatioSharingPair_pairwiseCPL_eq_alphaGammaCPL [Fintype XHat] [Nonempty XHat]
    {G0 G0' : XHat → ℝ} {ε : ℝ}
    (hG0_pos : ∀ i : XHat, 0 < G0 i) (hG0'_pos : ∀ i : XHat, 0 < G0' i)
    (hα : 0 < sparseAlphaParam G0 G0') (hγ : 0 < sparseGammaParam G0 G0') (hε : 0 ≤ ε) :
    ∃ G G' : XHat → ℝ,
      IsRatioSharingPair (ratioVec G0 G0') G G' ∧
      pairwiseCPL G G' ε =
        alphaGammaCPL (sparseAlphaParam G0 G0') (sparseGammaParam G0 G0') ε := by
  obtain ⟨x₀⟩ := ‹Nonempty XHat›
  obtain ⟨iMax, hiMax⟩ :=
    exists_ratioVec_eq_exp_sparseAlphaParam ⟨x₀, hG0_pos x₀, hG0'_pos x₀⟩
  obtain ⟨iMin, hiMin⟩ :=
    exists_ratioVec_eq_exp_neg_sparseGammaParam hG0_pos hG0'_pos
  obtain ⟨G, G', hpair, hobj⟩ :=
    exists_twoPoint_isRatioSharingPair hα hγ hiMax hiMin
  refine ⟨G, G', hpair, ?_⟩
  apply le_antisymm
  · exact pairwiseCPL_le_alphaGammaCPL_of_isRatioSharingPair hG0_pos hG0'_pos hα hγ hε hpair
  · rw [pairwiseCPL_apply, alphaGammaCPL_apply, ← hobj ε]
    exact Real.log_le_log (cplObjective_pos hpair.1 hpair.2.1 {iMax} ε)
      (le_maxCplObjective {iMax} G G' ε)

/-- Supremum of `pairwiseCPL` over the ratio-sharing family
$\mathcal{H}(Q) = \{(G, G') \mid \mathrm{IsRatioSharingPair}(Q, G, G')\}$ equals
`alphaGammaCPL α γ ε`. -/
theorem sSup_pairwiseCPL_isRatioSharingPair_eq_alphaGammaCPL [Fintype XHat] [Nonempty XHat]
    {G0 G0' : XHat → ℝ} {ε : ℝ}
    (hG0_pos : ∀ i : XHat, 0 < G0 i) (hG0'_pos : ∀ i : XHat, 0 < G0' i)
    (hα : 0 < sparseAlphaParam G0 G0') (hγ : 0 < sparseGammaParam G0 G0') (hε : 0 ≤ ε) :
    sSup ((fun p : (XHat → ℝ) × (XHat → ℝ) ↦ pairwiseCPL p.1 p.2 ε) ''
        {p | IsRatioSharingPair (ratioVec G0 G0') p.1 p.2}) =
      alphaGammaCPL (sparseAlphaParam G0 G0') (sparseGammaParam G0 G0') ε := by
  obtain ⟨G, G', hpair, heq⟩ :=
    exists_isRatioSharingPair_pairwiseCPL_eq_alphaGammaCPL hG0_pos hG0'_pos hα hγ hε
  apply le_antisymm
  · refine csSup_le ⟨pairwiseCPL G G' ε, ⟨(G, G'), hpair, rfl⟩⟩ ?_
    rintro _ ⟨⟨P1, P2⟩, hP, rfl⟩
    exact pairwiseCPL_le_alphaGammaCPL_of_isRatioSharingPair hG0_pos hG0'_pos hα hγ hε hP
  · rw [← heq]
    refine le_csSup ?_ ⟨(G, G'), hpair, rfl⟩
    refine ⟨alphaGammaCPL (sparseAlphaParam G0 G0') (sparseGammaParam G0 G0') ε, ?_⟩
    rintro _ ⟨⟨P1, P2⟩, hP, rfl⟩
    exact pairwiseCPL_le_alphaGammaCPL_of_isRatioSharingPair hG0_pos hG0'_pos hα hγ hε hP

/-- Supremum of `pairwiseCPL` over the strictly positive ratio-sharing family
$\mathcal{H}_+(Q) = \{(G, G') \mid \mathrm{IsPosRatioSharingPair}(Q, G, G')\}$ also equals
`alphaGammaCPL α γ ε`. -/
theorem sSup_pairwiseCPL_isPosRatioSharingPair_eq_alphaGammaCPL [Fintype XHat] [Nonempty XHat]
    {G0 G0' : XHat → ℝ} {ε : ℝ}
    (hG0 : IsProbDist G0) (hG0' : IsProbDist G0')
    (hG0_pos : ∀ i : XHat, 0 < G0 i) (hG0'_pos : ∀ i : XHat, 0 < G0' i)
    (hα : 0 < sparseAlphaParam G0 G0') (hγ : 0 < sparseGammaParam G0 G0') (hε : 0 ≤ ε) :
    sSup ((fun p : (XHat → ℝ) × (XHat → ℝ) ↦ pairwiseCPL p.1 p.2 ε) ''
        {p | IsPosRatioSharingPair (ratioVec G0 G0') p.1 p.2}) =
      alphaGammaCPL (sparseAlphaParam G0 G0') (sparseGammaParam G0 G0') ε := by
  let Q := ratioVec G0 G0'
  let α := sparseAlphaParam G0 G0'
  let γ := sparseGammaParam G0 G0'
  let S_img : Set ℝ := (fun p : (XHat → ℝ) × (XHat → ℝ) ↦ pairwiseCPL p.1 p.2 ε) ''
    {p | IsPosRatioSharingPair Q p.1 p.2}
  have hG0_pair : IsPosRatioSharingPair Q G0 G0' :=
    isPosRatioSharingPair_ratioVec hG0 hG0' hG0'_pos
  have hbdd : BddAbove S_img := by
    refine ⟨alphaGammaCPL α γ ε, ?_⟩
    rintro _ ⟨⟨P1, P2⟩, hP, rfl⟩
    exact pairwiseCPL_le_alphaGammaCPL_of_isRatioSharingPair hG0_pos hG0'_pos hα hγ hε hP.1
  apply le_antisymm
  · refine csSup_le ⟨pairwiseCPL G0 G0' ε, ⟨(G0, G0'), hG0_pair, rfl⟩⟩ ?_
    rintro _ ⟨⟨P1, P2⟩, hP, rfl⟩
    exact pairwiseCPL_le_alphaGammaCPL_of_isRatioSharingPair hG0_pos hG0'_pos hα hγ hε hP.1
  · obtain ⟨x₀⟩ := ‹Nonempty XHat›
    obtain ⟨iMax, hiMax⟩ :=
      exists_ratioVec_eq_exp_sparseAlphaParam ⟨x₀, hG0_pos x₀, hG0'_pos x₀⟩
    obtain ⟨iMin, hiMin⟩ :=
      exists_ratioVec_eq_exp_neg_sparseGammaParam hG0_pos hG0'_pos
    obtain ⟨GStar, G'Star, hStar, hobj⟩ :=
      exists_twoPoint_isRatioSharingPair hα hγ hiMax hiMin
    let η : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
    have hη_pos : ∀ n : ℕ, 0 < η n := fun n ↦ by positivity
    have hη_lt : ∀ n : ℕ, η n < 1 := fun n ↦ by
      dsimp [η]
      rw [div_lt_iff₀ (by positivity)]
      linarith
    let G_seq : ℕ → XHat → ℝ := fun n i ↦ (1 - η n) * GStar i + η n * G0 i
    let G'_seq : ℕ → XHat → ℝ := fun n i ↦ (1 - η n) * G'Star i + η n * G0' i
    have hpair_seq : ∀ n : ℕ, IsPosRatioSharingPair Q (G_seq n) (G'_seq n) := by
      intro n
      have h1m : 0 < 1 - η n := sub_pos.mpr (hη_lt n)
      have hG_prob : IsProbDist (G_seq n) := by
        rw [isProbDist_iff]
        refine ⟨fun i ↦ add_nonneg (mul_nonneg h1m.le (hStar.1.nonneg i))
          (mul_nonneg (hη_pos n).le (hG0.nonneg i)), ?_⟩
        simp only [G_seq, Finset.sum_add_distrib, ← Finset.mul_sum,
          hStar.1.sum_eq_one, hG0.sum_eq_one]
        ring
      have hG'_prob : IsProbDist (G'_seq n) := by
        rw [isProbDist_iff]
        refine ⟨fun i ↦ add_nonneg (mul_nonneg h1m.le (hStar.2.1.nonneg i))
          (mul_nonneg (hη_pos n).le (hG0'.nonneg i)), ?_⟩
        simp only [G'_seq, Finset.sum_add_distrib, ← Finset.mul_sum,
          hStar.2.1.sum_eq_one, hG0'.sum_eq_one]
        ring
      refine ⟨⟨hG_prob, hG'_prob, fun i ↦ ?_⟩, fun i ↦ ?_⟩
      · dsimp [G_seq, G'_seq]
        rw [hStar.2.2 i, hG0_pair.1.2.2 i]
        ring
      · dsimp [G'_seq]
        have h0 : 0 ≤ (1 - η n) * G'Star i := mul_nonneg h1m.le (hStar.2.1.nonneg i)
        have h1 : 0 < η n * G0' i := mul_pos (hη_pos n) (hG0'_pos i)
        linarith
    have hη_tendsto : Tendsto η atTop (nhds 0) := by
      have h1 : Tendsto ((fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) ∘ (fun n : ℕ ↦ n + 1))
          atTop (nhds 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      simpa [η, Function.comp_def, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two]
        using h1
    have hG_tendsto :
        Tendsto (fun n ↦ G_seq n iMax) atTop (nhds (GStar iMax)) := by
      have h1 : Tendsto (fun n ↦ (1 - η n) * GStar iMax + η n * G0 iMax) atTop
          (nhds ((1 - 0) * GStar iMax + 0 * G0 iMax)) :=
        ((tendsto_const_nhds.sub hη_tendsto).mul tendsto_const_nhds).add
          (hη_tendsto.mul tendsto_const_nhds)
      simpa using h1
    have hG'_tendsto :
        Tendsto (fun n ↦ G'_seq n iMax) atTop (nhds (G'Star iMax)) := by
      have h1 : Tendsto (fun n ↦ (1 - η n) * G'Star iMax + η n * G0' iMax) atTop
          (nhds ((1 - 0) * G'Star iMax + 0 * G0' iMax)) :=
        ((tendsto_const_nhds.sub hη_tendsto).mul tendsto_const_nhds).add
          (hη_tendsto.mul tendsto_const_nhds)
      simpa using h1
    have hobj_tendsto :
        Tendsto (fun n ↦ cplObjective {iMax} (G_seq n) (G'_seq n) ε) atTop
          (nhds (alphaGammaObjBound α γ ε)) := by
      have hfn : (fun n ↦ cplObjective {iMax} (G_seq n) (G'_seq n) ε) =
          fun n ↦ (1 + (Real.exp ε - 1) * G_seq n iMax) /
            (1 + (Real.exp ε - 1) * G'_seq n iMax) := by
        ext n
        rw [cplObjective_eq_linearFractional (hpair_seq n).1.1 (hpair_seq n).1.2.1,
          Finset.sum_singleton, Finset.sum_singleton]
      rw [hfn, ← hobj ε,
        cplObjective_eq_linearFractional hStar.1 hStar.2.1,
        Finset.sum_singleton, Finset.sum_singleton]
      have hnum : Tendsto (fun n ↦ 1 + (Real.exp ε - 1) * G_seq n iMax) atTop
          (nhds (1 + (Real.exp ε - 1) * GStar iMax)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.mul hG_tendsto)
      have hden : Tendsto (fun n ↦ 1 + (Real.exp ε - 1) * G'_seq n iMax) atTop
          (nhds (1 + (Real.exp ε - 1) * G'Star iMax)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.mul hG'_tendsto)
      have hden_ne : 1 + (Real.exp ε - 1) * G'Star iMax ≠ 0 := by
        simpa using (one_add_exp_sub_one_mul_sum_pos hStar.2.1 {iMax} ε).ne'
      exact hnum.div hden hden_ne
    have hlog_tendsto :
        Tendsto (fun n ↦ Real.log (cplObjective {iMax} (G_seq n) (G'_seq n) ε)) atTop
          (nhds (alphaGammaCPL α γ ε)) :=
      hobj_tendsto.log (alphaGammaObjBound_pos hα hγ hε).ne'
    refine le_of_tendsto' hlog_tendsto fun n ↦ ?_
    calc
      Real.log (cplObjective {iMax} (G_seq n) (G'_seq n) ε) ≤
          pairwiseCPL (G_seq n) (G'_seq n) ε :=
        Real.log_le_log (cplObjective_pos (hpair_seq n).1.1 (hpair_seq n).1.2.1 {iMax} ε)
          (le_maxCplObjective {iMax} (G_seq n) (G'_seq n) ε)
      _ ≤ sSup S_img :=
        le_csSup hbdd ⟨(G_seq n, G'_seq n), hpair_seq n, rfl⟩

/-- Supremum of `pairwiseCPL` over the positive boundary ratio-sharing family
$\tilde{\mathcal{H}} = \{(G, G') \mid \mathrm{IsPosRatioSharingPair}(\tilde{Q}, G, G')\}$ equals
`alphaGammaCPL α γ ε`. -/
theorem sSup_pairwiseCPL_boundary_eq_alphaGammaCPL [Fintype XHat]
    {Qtilde : XHat → ℝ} {α γ ε : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hε : 0 ≤ ε)
    (hQtilde : ∀ i : XHat, Qtilde i = Real.exp α ∨ Qtilde i = Real.exp (-γ))
    (hmax : ∃ i : XHat, Qtilde i = Real.exp α)
    (hmin : ∃ i : XHat, Qtilde i = Real.exp (-γ)) :
    sSup ((fun p : (XHat → ℝ) × (XHat → ℝ) ↦ pairwiseCPL p.1 p.2 ε) ''
        {p | IsPosRatioSharingPair Qtilde p.1 p.2}) =
      alphaGammaCPL α γ ε := by
  obtain ⟨G, G', hpair⟩ :=
    exists_isPosRatioSharingPair_of_boundary hα hγ hQtilde hmax hmin
  have heq : pairwiseCPL G G' ε = alphaGammaCPL α γ ε :=
    pairwiseCPL_eq_alphaGammaCPL_of_boundary hα hγ hε hQtilde hpair.1
  apply le_antisymm
  · refine csSup_le ⟨pairwiseCPL G G' ε, ⟨(G, G'), hpair, rfl⟩⟩ ?_
    rintro _ ⟨⟨P1, P2⟩, hP, rfl⟩
    exact (pairwiseCPL_eq_alphaGammaCPL_of_boundary hα hγ hε hQtilde hP.1).le
  · rw [← heq]
    refine le_csSup ?_ ⟨(G, G'), hpair, rfl⟩
    refine ⟨alphaGammaCPL α γ ε, ?_⟩
    rintro _ ⟨⟨P1, P2⟩, hP, rfl⟩
    exact (pairwiseCPL_eq_alphaGammaCPL_of_boundary hα hγ hε hQtilde hP.1).le

/-- Complete statement of the likelihood-ratio approximation theorem: for any positive probability
distributions $G_0, G'_0$ on $\hat{\mathcal{X}}$ with ratio vector $Q = G_0 \oslash G'_0$,
$\alpha = \mathrm{sparseAlphaParam}(G_0, G'_0) > 0$,
$\gamma = \mathrm{sparseGammaParam}(G_0, G'_0) > 0$, $\varepsilon \ge 0$, and any boundary ratio
vector $\tilde{Q} \in \{e^\alpha, e^{-\gamma}\}^{\hat{\mathcal{X}}}$ attaining both $e^\alpha$ and
$e^{-\gamma}$, the supremum of `pairwiseCPL` over $\mathcal{H}(Q)$ equals the supremum over
$\tilde{\mathcal{H}}(\tilde{Q})$ and equals `alphaGammaCPL α γ ε`. -/
theorem sSup_pairwiseCPL_eq_sSup_boundary_eq_alphaGammaCPL [Fintype XHat] [Nonempty XHat]
    {G0 G0' Qtilde : XHat → ℝ} {ε : ℝ}
    (hG0_pos : ∀ i : XHat, 0 < G0 i) (hG0'_pos : ∀ i : XHat, 0 < G0' i)
    (hα : 0 < sparseAlphaParam G0 G0') (hγ : 0 < sparseGammaParam G0 G0') (hε : 0 ≤ ε)
    (hQtilde : ∀ i : XHat,
      Qtilde i = Real.exp (sparseAlphaParam G0 G0') ∨
        Qtilde i = Real.exp (-sparseGammaParam G0 G0'))
    (hmax : ∃ i : XHat, Qtilde i = Real.exp (sparseAlphaParam G0 G0'))
    (hmin : ∃ i : XHat, Qtilde i = Real.exp (-sparseGammaParam G0 G0')) :
    sSup ((fun p : (XHat → ℝ) × (XHat → ℝ) ↦ pairwiseCPL p.1 p.2 ε) ''
        {p | IsRatioSharingPair (ratioVec G0 G0') p.1 p.2}) =
      alphaGammaCPL (sparseAlphaParam G0 G0') (sparseGammaParam G0 G0') ε ∧
    sSup ((fun p : (XHat → ℝ) × (XHat → ℝ) ↦ pairwiseCPL p.1 p.2 ε) ''
        {p | IsPosRatioSharingPair Qtilde p.1 p.2}) =
      alphaGammaCPL (sparseAlphaParam G0 G0') (sparseGammaParam G0 G0') ε :=
  ⟨sSup_pairwiseCPL_isRatioSharingPair_eq_alphaGammaCPL hG0_pos hG0'_pos hα hγ hε,
    sSup_pairwiseCPL_boundary_eq_alphaGammaCPL hα hγ hε hQtilde hmax hmin⟩

end LikelihoodRatioApproximation

/-! ### Section 4.2.1 & Appendix D: Parameter Ordering Under Swapped Distributions -/

section SwappedParameterOrdering

variable {XHat : Type*}

/-- Swapping $(G, G')$ maps `sparseAlphaParam G' G` to `sparseGammaParam G G'`. -/
lemma sparseAlphaParam_swap [Fintype XHat] [Nonempty XHat] (G G' : XHat → ℝ) :
    sparseAlphaParam G' G = sparseGammaParam G G' := rfl

/-- Swapping $(G, G')$ maps `sparseGammaParam G' G` to `sparseAlphaParam G G'`. -/
lemma sparseGammaParam_swap [Fintype XHat] [Nonempty XHat] (G G' : XHat → ℝ) :
    sparseGammaParam G' G = sparseAlphaParam G G' := rfl

/-- For $\alpha > 0$ and $\gamma > 0$, the denominator
$e^\varepsilon(e^\gamma - 1) + e^\gamma(e^\alpha - 1)$ of `alphaGammaObjBound α γ ε` is strictly
positive for every $\varepsilon \in \mathbb{R}$. -/
lemma alphaGammaObjBound_denom_pos {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ) (ε : ℝ) :
    0 < Real.exp ε * (Real.exp γ - 1) + Real.exp γ * (Real.exp α - 1) := by
  have hα1 : 0 < Real.exp α - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hα)
  have hγ1 : 0 < Real.exp γ - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hγ)
  exact add_pos (mul_pos (Real.exp_pos ε) hγ1) (mul_pos (Real.exp_pos γ) hα1)

/-- Exact rational difference identity between `alphaGammaObjBound α₁ γ₁ ε` and the swapped
bound `alphaGammaObjBound γ₁ α₁ ε` for $\alpha_1 > 0$ and $\gamma_1 > 0$:
$U_1 - U_2 = \frac{(e^{\alpha_1} - 1)(e^{\alpha_1} - e^{\gamma_1})(e^{\gamma_1} - 1)
(e^\varepsilon - 1)^2}{\lambda_1 \lambda_2}$. -/
theorem alphaGammaObjBound_sub_swap {α₁ γ₁ ε : ℝ} (hα₁ : 0 < α₁) (hγ₁ : 0 < γ₁) :
    alphaGammaObjBound α₁ γ₁ ε - alphaGammaObjBound γ₁ α₁ ε =
      (Real.exp α₁ - 1) * (Real.exp α₁ - Real.exp γ₁) * (Real.exp γ₁ - 1) *
        (Real.exp ε - 1) ^ 2 /
        ((Real.exp ε * (Real.exp γ₁ - 1) + Real.exp γ₁ * (Real.exp α₁ - 1)) *
          (Real.exp ε * (Real.exp α₁ - 1) + Real.exp α₁ * (Real.exp γ₁ - 1))) := by
  have h1 : Real.exp ε * (Real.exp γ₁ - 1) + Real.exp γ₁ * (Real.exp α₁ - 1) ≠ 0 :=
    (alphaGammaObjBound_denom_pos hα₁ hγ₁ ε).ne'
  have h2 : Real.exp ε * (Real.exp α₁ - 1) + Real.exp α₁ * (Real.exp γ₁ - 1) ≠ 0 :=
    (alphaGammaObjBound_denom_pos hγ₁ hα₁ ε).ne'
  simp only [alphaGammaObjBound_apply]
  rw [div_sub_div _ _ h1 h2, Real.exp_add α₁ ε, Real.exp_add γ₁ ε]
  congr 1
  ring

/-- For $\alpha_1 > 0$, $\gamma_1 > 0$, and $\varepsilon > 0$,
$\alpha_1 \ge \gamma_1 \iff F^\star(\alpha_1, \gamma_1, \varepsilon) \ge
F^\star(\gamma_1, \alpha_1, \varepsilon)$. -/
theorem alphaGammaObjBound_ge_swap_iff {α₁ γ₁ ε : ℝ}
    (hα₁ : 0 < α₁) (hγ₁ : 0 < γ₁) (hε : 0 < ε) :
    γ₁ ≤ α₁ ↔ alphaGammaObjBound γ₁ α₁ ε ≤ alphaGammaObjBound α₁ γ₁ ε := by
  have hsub : 0 ≤ alphaGammaObjBound α₁ γ₁ ε - alphaGammaObjBound γ₁ α₁ ε ↔
      alphaGammaObjBound γ₁ α₁ ε ≤ alphaGammaObjBound α₁ γ₁ ε := sub_nonneg
  rw [← hsub, alphaGammaObjBound_sub_swap hα₁ hγ₁]
  have hα_pos : 0 < Real.exp α₁ - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hα₁)
  have hγ_pos : 0 < Real.exp γ₁ - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hγ₁)
  have hε_pos : 0 < (Real.exp ε - 1) ^ 2 :=
    sq_pos_of_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr hε))
  have h1 : 0 < Real.exp ε * (Real.exp γ₁ - 1) + Real.exp γ₁ * (Real.exp α₁ - 1) :=
    alphaGammaObjBound_denom_pos hα₁ hγ₁ ε
  have h2 : 0 < Real.exp ε * (Real.exp α₁ - 1) + Real.exp α₁ * (Real.exp γ₁ - 1) :=
    alphaGammaObjBound_denom_pos hγ₁ hα₁ ε
  have hden : 0 < (Real.exp ε * (Real.exp γ₁ - 1) + Real.exp γ₁ * (Real.exp α₁ - 1)) *
      (Real.exp ε * (Real.exp α₁ - 1) + Real.exp α₁ * (Real.exp γ₁ - 1)) :=
    mul_pos h1 h2
  rw [div_nonneg_iff]
  constructor
  · intro hle
    left
    have hdiff : 0 ≤ Real.exp α₁ - Real.exp γ₁ :=
      sub_nonneg.mpr (Real.exp_le_exp.mpr hle)
    exact ⟨mul_nonneg (mul_nonneg (mul_nonneg hα_pos.le hdiff) hγ_pos.le) hε_pos.le, hden.le⟩
  · rintro (⟨hnum, _⟩ | ⟨_, hden_le⟩)
    · have hdiff : 0 ≤ Real.exp α₁ - Real.exp γ₁ := by
        have hpos_fac : 0 < (Real.exp α₁ - 1) * (Real.exp γ₁ - 1) * (Real.exp ε - 1) ^ 2 :=
          mul_pos (mul_pos hα_pos hγ_pos) hε_pos
        have hrew : (Real.exp α₁ - 1) * (Real.exp α₁ - Real.exp γ₁) * (Real.exp γ₁ - 1) *
            (Real.exp ε - 1) ^ 2 =
            (Real.exp α₁ - Real.exp γ₁) *
              ((Real.exp α₁ - 1) * (Real.exp γ₁ - 1) * (Real.exp ε - 1) ^ 2) := by ring
        rw [hrew] at hnum
        exact nonneg_of_mul_nonneg_left hnum hpos_fac
      exact Real.exp_le_exp.mp (sub_nonneg.mp hdiff)
    · linarith

/-- Equivalence between parameter ordering $\alpha_1 \ge \gamma_1$ and CPL ordering
$\mathrm{CPL}(\alpha_1, \gamma_1, \varepsilon) \ge \mathrm{CPL}(\gamma_1, \alpha_1, \varepsilon)$
for $\alpha_1 > 0$, $\gamma_1 > 0$, and $\varepsilon > 0$. -/
theorem alphaGammaCPL_ge_swap_iff {α₁ γ₁ ε : ℝ}
    (hα₁ : 0 < α₁) (hγ₁ : 0 < γ₁) (hε : 0 < ε) :
    γ₁ ≤ α₁ ↔ alphaGammaCPL γ₁ α₁ ε ≤ alphaGammaCPL α₁ γ₁ ε := by
  rw [alphaGammaObjBound_ge_swap_iff hα₁ hγ₁ hε, alphaGammaCPL_apply, alphaGammaCPL_apply]
  exact (Real.log_le_log_iff (alphaGammaObjBound_pos hγ₁ hα₁ hε.le)
    (alphaGammaObjBound_pos hα₁ hγ₁ hε.le)).symm

end SwappedParameterOrdering

end Papers.arxiv_2608_03737
