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
import Mathlib.Data.Fin.VecNotation

/-!
# Sparse Distribution $(\alpha, \gamma, \delta)$ CPL Characterization and Threshold Optimality

This module formalizes the sparse-distribution $(\alpha, \gamma, \delta)$ Correlation-Induced
Privacy Leakage (CPL) characterization, its exact attainability, and the threshold subset
optimality property underlying the HCC algorithm from Section 4.2.2, Appendix E, and Appendix A of
Sandaru Jayawardana, Sennur Ulukus, Ming Ding, and Kanchana Thilakarathna, *Dependency Triad: A
Metric to Quantify the Dependencies Between Attributes for Local Differential Privacy*
(`arXiv:2608.03737v1`), under standard Lean axioms:

1. **Fixed-subset one-dimensional relaxation (Appendix E.1)**: intersection coordinate
   `fixedSubsetIntersectGPrime`, affine upper envelope `fixedSubsetUpperG`, relaxed
   linear-fractional objective `fixedSubsetUpperFn`, three-case closed-form optimum
   `fixedSubsetOptVal`, global upper bound `fixedSubsetUpperFn_le_fixedSubsetOptVal`, and
   exact attainment `exists_fixedSubsetUpperFn_eq_fixedSubsetOptVal`.
2. **Slack monotonicity (Corollary E.1)**: monotonicity of `fixedSubsetUpperFn` and
   `fixedSubsetOptVal` in both aggregate slack parameters $(\tilde{\delta}, \hat{\delta})$.
3. **Sparse $(\alpha, \gamma, \delta)$ CPL upper bound and attainability (Theorem 4.3)**:
   diagonal specialization `fixedSubsetOptVal_diag_eq_exp_alphaGammaDeltaCPL`, subset bound
   `cplObjective_le_exp_alphaGammaDeltaCPL`, pairwise CPL bounds
   `pairwiseCPL_le_alphaGammaDeltaCPL` and `pairwiseCPL_le_sparse_alphaGammaDeltaCPL`, and exact
   four-point attainability `exists_probDist_eq_alphaGammaDeltaCPL`.
4. **Greedy threshold subset optimality (Appendix A, Algorithm 3)**: threshold subset
   `thresholdSubset`, greedy insertion monotonicity `cplObjective_le_insert_of_threshold`,
   exact maximality `cplObjective_thresholdSubset_eq_maxCplObjective` and
   `exists_threshold_subset_eq_maxCplObjective`, and a concrete non-degenerate sparse witness
   `exists_nondegenerate_sparse_cpl_witness`.

## Main declarations

- `Papers.arxiv_2608_03737.fixedSubsetIntersectGPrime`,
  `Papers.arxiv_2608_03737.fixedSubsetIntersectGPrime_diag`,
  `Papers.arxiv_2608_03737.fixedSubsetUpperG`,
  `Papers.arxiv_2608_03737.fixedSubsetUpperFn`,
  `Papers.arxiv_2608_03737.fixedSubsetOptVal`,
  `Papers.arxiv_2608_03737.fixedSubsetUpperFn_le_fixedSubsetOptVal`,
  `Papers.arxiv_2608_03737.exists_fixedSubsetUpperFn_eq_fixedSubsetOptVal`: fixed-subset
  one-dimensional relaxation, upper bound, and attainment of $V^\star$.
- `Papers.arxiv_2608_03737.fixedSubsetUpperFn_mono_deltas`,
  `Papers.arxiv_2608_03737.fixedSubsetOptVal_mono_deltas`: monotonicity of the relaxed
  objective and its optimum with respect to $(\tilde{\delta}, \hat{\delta})$.
- `Papers.arxiv_2608_03737.fixedSubsetOptVal_diag_eq_exp_alphaGammaDeltaCPL`,
  `Papers.arxiv_2608_03737.sparseDeltaParam_le_one`,
  `Papers.arxiv_2608_03737.cplObjective_le_exp_alphaGammaDeltaCPL`,
  `Papers.arxiv_2608_03737.pairwiseCPL_le_alphaGammaDeltaCPL`,
  `Papers.arxiv_2608_03737.pairwiseCPL_le_sparse_alphaGammaDeltaCPL`,
  `Papers.arxiv_2608_03737.exists_probDist_eq_alphaGammaDeltaCPL`: global sparse CPL upper
  bound and exact four-point attainability.
- `Papers.arxiv_2608_03737.thresholdSubset`,
  `Papers.arxiv_2608_03737.mem_thresholdSubset_iff`,
  `Papers.arxiv_2608_03737.cplObjective_le_insert_of_threshold`,
  `Papers.arxiv_2608_03737.cplObjective_thresholdSubset_eq_maxCplObjective`,
  `Papers.arxiv_2608_03737.exists_threshold_subset_eq_maxCplObjective`,
  `Papers.arxiv_2608_03737.exists_nondegenerate_sparse_cpl_witness`: greedy threshold subset
  characterization of `maxCplObjective` and intended-domain sparse witness.

## Source correspondence

From `arXiv:2608.03737`:

- Appendix E.1 (`paper/proof_alpha_beta_delta.tex:18-195`), Equations (36)–(47):
  `fixedSubsetIntersectGPrime`, `fixedSubsetUpperG`, `fixedSubsetUpperFn`, `fixedSubsetOptVal`,
  `fixedSubsetUpperFn_le_fixedSubsetOptVal`, `exists_fixedSubsetUpperFn_eq_fixedSubsetOptVal`.
- Appendix E, Corollary E.1 (`paper/proof_alpha_beta_delta.tex:286-306`):
  `fixedSubsetUpperFn_mono_deltas`, `fixedSubsetOptVal_mono_deltas`.
- Section 4.2.2 (`paper/4-methodology.tex:106-151`) and Appendix E.2
  (`paper/proof_alpha_beta_delta.tex:197-284`), Theorem 4.3:
  `fixedSubsetOptVal_diag_eq_exp_alphaGammaDeltaCPL`, `cplObjective_le_exp_alphaGammaDeltaCPL`,
  `pairwiseCPL_le_alphaGammaDeltaCPL`, `pairwiseCPL_le_sparse_alphaGammaDeltaCPL`,
  `exists_probDist_eq_alphaGammaDeltaCPL`.
- Appendix A (`main.tex:481-506`), Algorithm 3:
  `thresholdSubset`, `mem_thresholdSubset_iff`, `cplObjective_le_insert_of_threshold`,
  `cplObjective_thresholdSubset_eq_maxCplObjective`,
  `exists_threshold_subset_eq_maxCplObjective`.

## Formalization Notes

None in the results covered by this module.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2608_03737

open Filter InformationTheory ProbabilityTheory

/-! ### Fixed-Subset One-Dimensional Relaxation -/

section FixedSubsetRelaxation

/-- Intersection coordinate
$g'_{\mathrm{int}}(\alpha, \gamma, \tilde{\delta}, \hat{\delta}) =
\frac{e^\gamma - 1 - \tilde{\delta} e^\gamma + \hat{\delta}}{e^{\alpha + \gamma} - 1}$
of the two affine upper bounds on $g = \sum_{i \in S} G_i$ in terms of
$g' = \sum_{i \in S} G'_i$. -/
@[expose]
noncomputable def fixedSubsetIntersectGPrime (α γ δTilde δHat : ℝ) : ℝ :=
  (Real.exp γ - 1 - δTilde * Real.exp γ + δHat) / (Real.exp (α + γ) - 1)

/-- Unfolding formula for `fixedSubsetIntersectGPrime`. -/
lemma fixedSubsetIntersectGPrime_def (α γ δTilde δHat : ℝ) :
    fixedSubsetIntersectGPrime α γ δTilde δHat =
      (Real.exp γ - 1 - δTilde * Real.exp γ + δHat) / (Real.exp (α + γ) - 1) := rfl

/-- Pointwise evaluation formula for `fixedSubsetIntersectGPrime`. -/
@[simp, grind =]
lemma fixedSubsetIntersectGPrime_apply (α γ δTilde δHat : ℝ) :
    fixedSubsetIntersectGPrime α γ δTilde δHat =
      (Real.exp γ - 1 - δTilde * Real.exp γ + δHat) / (Real.exp (α + γ) - 1) := rfl

/-- Diagonal specialization: when $\tilde{\delta} = \hat{\delta} = \delta$,
`fixedSubsetIntersectGPrime α γ δ δ` coincides with `optGPrime α γ δ`. -/
lemma fixedSubsetIntersectGPrime_diag (α γ δ : ℝ) :
    fixedSubsetIntersectGPrime α γ δ δ = optGPrime α γ δ := by
  simp only [fixedSubsetIntersectGPrime_apply, optGPrime_apply]
  congr 1; ring

/-- Envelope upper bound
$\overline{g}(g') = \min\bigl\{1,\, e^\alpha g' + \tilde{\delta},\,
\frac{e^\gamma + \hat{\delta} + g' - 1}{e^\gamma}\bigr\}$
on $g = \sum_{i \in S} G_i$ as a function of $g' = \sum_{i \in S} G'_i$. -/
@[expose]
noncomputable def fixedSubsetUpperG (α γ δTilde δHat g' : ℝ) : ℝ :=
  min 1 (min (Real.exp α * g' + δTilde) ((Real.exp γ + δHat + g' - 1) / Real.exp γ))

/-- Function-level unfolding formula for `fixedSubsetUpperG`. -/
lemma fixedSubsetUpperG_def (α γ δTilde δHat : ℝ) :
    fixedSubsetUpperG α γ δTilde δHat = fun g' ↦
      min 1 (min (Real.exp α * g' + δTilde) ((Real.exp γ + δHat + g' - 1) / Real.exp γ)) := rfl

/-- Pointwise evaluation formula for `fixedSubsetUpperG`. -/
@[simp, grind =]
lemma fixedSubsetUpperG_apply (α γ δTilde δHat g' : ℝ) :
    fixedSubsetUpperG α γ δTilde δHat g' =
      min 1 (min (Real.exp α * g' + δTilde) ((Real.exp γ + δHat + g' - 1) / Real.exp γ)) := rfl

/-- Relaxed fixed-subset linear-fractional upper bound
$V(g') = \frac{1 + \overline{g}(g')(e^\varepsilon - 1)}{1 + g'(e^\varepsilon - 1)}$. -/
@[expose]
noncomputable def fixedSubsetUpperFn (α γ δTilde δHat ε g' : ℝ) : ℝ :=
  (1 + fixedSubsetUpperG α γ δTilde δHat g' * (Real.exp ε - 1)) /
    (1 + g' * (Real.exp ε - 1))

/-- Function-level unfolding formula for `fixedSubsetUpperFn`. -/
lemma fixedSubsetUpperFn_def (α γ δTilde δHat ε : ℝ) :
    fixedSubsetUpperFn α γ δTilde δHat ε = fun g' ↦
      (1 + fixedSubsetUpperG α γ δTilde δHat g' * (Real.exp ε - 1)) /
        (1 + g' * (Real.exp ε - 1)) := rfl

/-- Pointwise evaluation formula for `fixedSubsetUpperFn`. -/
@[simp, grind =]
lemma fixedSubsetUpperFn_apply (α γ δTilde δHat ε g' : ℝ) :
    fixedSubsetUpperFn α γ δTilde δHat ε g' =
      (1 + fixedSubsetUpperG α γ δTilde δHat g' * (Real.exp ε - 1)) /
        (1 + g' * (Real.exp ε - 1)) := rfl

/-- Three-case closed-form optimal value $V^\star(\alpha, \gamma, \tilde{\delta}, \hat{\delta},
\varepsilon)$ of the relaxed fixed-subset problem over $g' \in [0, 1]$. -/
@[expose]
noncomputable def fixedSubsetOptVal (α γ δTilde δHat ε : ℝ) : ℝ :=
  if fixedSubsetIntersectGPrime α γ δTilde δHat ≤ 0 then
    1 + Real.exp (-γ) * (Real.exp γ + δHat - 1) * (Real.exp ε - 1)
  else if fixedSubsetIntersectGPrime α γ δTilde δHat ≤ (1 - δTilde) / Real.exp α then
    if Real.exp α - 1 - δTilde * (Real.exp ε - 1) < 0 then
      1 + δTilde * (Real.exp ε - 1)
    else
      (Real.exp (α + γ + ε) - Real.exp α * (-1 + δHat) +
          Real.exp (α + ε) * (-1 + δHat) + δTilde - Real.exp ε * δTilde - 1) /
        (-δHat + Real.exp ε * (-1 + δHat - Real.exp γ * (-1 + δTilde)) +
          Real.exp γ * (-1 + Real.exp α + δTilde))
  else
    if Real.exp α - 1 - δTilde * (Real.exp ε - 1) < 0 then
      1 + δTilde * (Real.exp ε - 1)
    else
      Real.exp (ε + α) / (Real.exp α + (1 - δTilde) * (Real.exp ε - 1))

/-- Unfolding formula for `fixedSubsetOptVal`. -/
lemma fixedSubsetOptVal_def (α γ δTilde δHat ε : ℝ) :
    fixedSubsetOptVal α γ δTilde δHat ε =
      if fixedSubsetIntersectGPrime α γ δTilde δHat ≤ 0 then
        1 + Real.exp (-γ) * (Real.exp γ + δHat - 1) * (Real.exp ε - 1)
      else if fixedSubsetIntersectGPrime α γ δTilde δHat ≤ (1 - δTilde) / Real.exp α then
        if Real.exp α - 1 - δTilde * (Real.exp ε - 1) < 0 then
          1 + δTilde * (Real.exp ε - 1)
        else
          (Real.exp (α + γ + ε) - Real.exp α * (-1 + δHat) +
              Real.exp (α + ε) * (-1 + δHat) + δTilde - Real.exp ε * δTilde - 1) /
            (-δHat + Real.exp ε * (-1 + δHat - Real.exp γ * (-1 + δTilde)) +
              Real.exp γ * (-1 + Real.exp α + δTilde))
      else
        if Real.exp α - 1 - δTilde * (Real.exp ε - 1) < 0 then
          1 + δTilde * (Real.exp ε - 1)
        else
          Real.exp (ε + α) / (Real.exp α + (1 - δTilde) * (Real.exp ε - 1)) := rfl

/-- Pointwise evaluation formula for `fixedSubsetOptVal`. -/
@[simp, grind =]
lemma fixedSubsetOptVal_apply (α γ δTilde δHat ε : ℝ) :
    fixedSubsetOptVal α γ δTilde δHat ε =
      if fixedSubsetIntersectGPrime α γ δTilde δHat ≤ 0 then
        1 + Real.exp (-γ) * (Real.exp γ + δHat - 1) * (Real.exp ε - 1)
      else if fixedSubsetIntersectGPrime α γ δTilde δHat ≤ (1 - δTilde) / Real.exp α then
        if Real.exp α - 1 - δTilde * (Real.exp ε - 1) < 0 then
          1 + δTilde * (Real.exp ε - 1)
        else
          (Real.exp (α + γ + ε) - Real.exp α * (-1 + δHat) +
              Real.exp (α + ε) * (-1 + δHat) + δTilde - Real.exp ε * δTilde - 1) /
            (-δHat + Real.exp ε * (-1 + δHat - Real.exp γ * (-1 + δTilde)) +
              Real.exp γ * (-1 + Real.exp α + δTilde))
      else
        if Real.exp α - 1 - δTilde * (Real.exp ε - 1) < 0 then
          1 + δTilde * (Real.exp ε - 1)
        else
          Real.exp (ε + α) / (Real.exp α + (1 - δTilde) * (Real.exp ε - 1)) := rfl

private lemma one_add_mul_exp_sub_one_pos {ε g' : ℝ} (hε : 0 ≤ ε) (hg' : 0 ≤ g') :
    0 < 1 + g' * (Real.exp ε - 1) := by
  linarith [mul_nonneg hg' (sub_nonneg.mpr (Real.one_le_exp hε))]

private lemma linearBound1_le_linearBound2_iff {α γ δTilde δHat g' : ℝ} (hαγ : 0 < α + γ) :
    Real.exp α * g' + δTilde ≤ (Real.exp γ + δHat + g' - 1) / Real.exp γ ↔
      g' ≤ fixedSubsetIntersectGPrime α γ δTilde δHat := by
  have hD : 0 < Real.exp (α + γ) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hαγ)
  rw [le_div_iff₀ (Real.exp_pos γ), fixedSubsetIntersectGPrime_apply, le_div_iff₀ hD]
  have hmul : (Real.exp α * g' + δTilde) * Real.exp γ =
      Real.exp (α + γ) * g' + δTilde * Real.exp γ := by rw [Real.exp_add]; ring
  rw [hmul]; constructor <;> intro h <;> linarith

private lemma linearBound2_le_linearBound1_iff {α γ δTilde δHat g' : ℝ} (hαγ : 0 < α + γ) :
    (Real.exp γ + δHat + g' - 1) / Real.exp γ ≤ Real.exp α * g' + δTilde ↔
      fixedSubsetIntersectGPrime α γ δTilde δHat ≤ g' := by
  have hD : 0 < Real.exp (α + γ) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hαγ)
  rw [div_le_iff₀ (Real.exp_pos γ), fixedSubsetIntersectGPrime_apply, div_le_iff₀ hD]
  have hmul : (Real.exp α * g' + δTilde) * Real.exp γ =
      Real.exp (α + γ) * g' + δTilde * Real.exp γ := by rw [Real.exp_add]; ring
  rw [hmul]; constructor <;> intro h <;> linarith

private lemma linearBound1_eq_linearBound2_at_intersect {α γ δTilde δHat : ℝ} (hαγ : α + γ ≠ 0) :
    Real.exp α * fixedSubsetIntersectGPrime α γ δTilde δHat + δTilde =
      (Real.exp γ + δHat + fixedSubsetIntersectGPrime α γ δTilde δHat - 1) / Real.exp γ := by
  have hD : Real.exp (α + γ) - 1 ≠ 0 := by simp [sub_eq_zero, hαγ]
  have hG : Real.exp γ ≠ 0 := (Real.exp_pos γ).ne'
  rw [fixedSubsetIntersectGPrime_apply]; field_simp [hD, hG]; rw [Real.exp_add]; ring

private lemma case2_ratio_eq_linearBound1 {α γ δTilde δHat ε : ℝ} (hαγ : α + γ ≠ 0) :
    (1 + (Real.exp α * fixedSubsetIntersectGPrime α γ δTilde δHat + δTilde) *
        (Real.exp ε - 1)) /
      (1 + fixedSubsetIntersectGPrime α γ δTilde δHat * (Real.exp ε - 1)) =
      (Real.exp (α + γ + ε) - Real.exp α * (-1 + δHat) +
          Real.exp (α + ε) * (-1 + δHat) + δTilde - Real.exp ε * δTilde - 1) /
        (-δHat + Real.exp ε * (-1 + δHat - Real.exp γ * (-1 + δTilde)) +
          Real.exp γ * (-1 + Real.exp α + δTilde)) := by
  have hD : Real.exp (α + γ) - 1 ≠ 0 := by simp [sub_eq_zero, hαγ]
  have hnum : 1 + (Real.exp α * fixedSubsetIntersectGPrime α γ δTilde δHat + δTilde) *
        (Real.exp ε - 1) =
      (Real.exp (α + γ + ε) - Real.exp α * (-1 + δHat) +
          Real.exp (α + ε) * (-1 + δHat) + δTilde - Real.exp ε * δTilde - 1) /
        (Real.exp (α + γ) - 1) := by
    rw [fixedSubsetIntersectGPrime_apply, eq_div_iff hD]
    have h₁ : (1 + (Real.exp α * ((Real.exp γ - 1 - δTilde * Real.exp γ + δHat) /
          (Real.exp (α + γ) - 1)) + δTilde) * (Real.exp ε - 1)) * (Real.exp (α + γ) - 1) =
        (Real.exp (α + γ) - 1) +
          (Real.exp α * (Real.exp γ - 1 - δTilde * Real.exp γ + δHat) +
            δTilde * (Real.exp (α + γ) - 1)) * (Real.exp ε - 1) := by field_simp [hD]
    rw [h₁, Real.exp_add (α + γ) ε, Real.exp_add α γ, Real.exp_add α ε]; ring
  have hden : 1 + fixedSubsetIntersectGPrime α γ δTilde δHat * (Real.exp ε - 1) =
      (-δHat + Real.exp ε * (-1 + δHat - Real.exp γ * (-1 + δTilde)) +
          Real.exp γ * (-1 + Real.exp α + δTilde)) /
        (Real.exp (α + γ) - 1) := by
    rw [fixedSubsetIntersectGPrime_apply, eq_div_iff hD]
    have h₂ : (1 + (Real.exp γ - 1 - δTilde * Real.exp γ + δHat) /
          (Real.exp (α + γ) - 1) * (Real.exp ε - 1)) * (Real.exp (α + γ) - 1) =
        (Real.exp (α + γ) - 1) +
          (Real.exp γ - 1 - δTilde * Real.exp γ + δHat) * (Real.exp ε - 1) := by field_simp [hD]
    rw [h₂, Real.exp_add α γ]; ring
  rw [hnum, hden, div_div_div_cancel_right₀ hD]

private lemma case3_ratio_eq_sat (α δTilde ε : ℝ) :
    (1 + (1 : ℝ) * (Real.exp ε - 1)) /
        (1 + (1 - δTilde) / Real.exp α * (Real.exp ε - 1)) =
      Real.exp (ε + α) / (Real.exp α + (1 - δTilde) * (Real.exp ε - 1)) := by
  have hA : Real.exp α ≠ 0 := (Real.exp_pos α).ne'
  have hden : 1 + (1 - δTilde) / Real.exp α * (Real.exp ε - 1) =
      (Real.exp α + (1 - δTilde) * (Real.exp ε - 1)) / Real.exp α := by field_simp [hA]
  rw [hden, one_mul, add_sub_cancel, div_div_eq_mul_div, Real.exp_add]

private lemma fixedSubsetUpperFn_le_of_upperG_le {α γ δTilde δHat ε g' b : ℝ}
    (hε : 0 ≤ ε) (hg' : 0 ≤ g') (hb : fixedSubsetUpperG α γ δTilde δHat g' ≤ b) :
    fixedSubsetUpperFn α γ δTilde δHat ε g' ≤
      (1 + b * (Real.exp ε - 1)) / (1 + g' * (Real.exp ε - 1)) := by
  rw [fixedSubsetUpperFn_apply]
  refine div_le_div_of_nonneg_right ?_ (one_add_mul_exp_sub_one_pos hε hg').le
  linarith [mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr (Real.one_le_exp hε))]

private lemma branch0_eq (ε x : ℝ) :
    (1 + (1 : ℝ) * (Real.exp ε - 1)) / (1 + x * (Real.exp ε - 1)) =
      linearFractionalFn 0 (Real.exp ε) (Real.exp ε - 1) 1 x := by
  rw [linearFractionalFn_apply]; congr 1 <;> ring

private lemma branch1_eq (α δTilde ε x : ℝ) :
    (1 + (Real.exp α * x + δTilde) * (Real.exp ε - 1)) / (1 + x * (Real.exp ε - 1)) =
      linearFractionalFn (Real.exp α * (Real.exp ε - 1)) (1 + δTilde * (Real.exp ε - 1))
        (Real.exp ε - 1) 1 x := by
  rw [linearFractionalFn_apply]; congr 1 <;> ring

private lemma branch2_eq (γ δHat ε x : ℝ) :
    (1 + ((Real.exp γ + δHat + x - 1) / Real.exp γ) * (Real.exp ε - 1)) /
        (1 + x * (Real.exp ε - 1)) =
      linearFractionalFn (Real.exp (-γ) * (Real.exp ε - 1))
        (1 + Real.exp (-γ) * (Real.exp γ + δHat - 1) * (Real.exp ε - 1))
        (Real.exp ε - 1) 1 x := by
  rw [linearFractionalFn_apply]
  congr 1
  · rw [div_eq_mul_inv, ← Real.exp_neg]; ring
  · ring

private lemma denom_prod_pos {ε x₁ x₂ : ℝ} (hε : 0 ≤ ε) (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) :
    0 < ((Real.exp ε - 1) * x₁ + 1) * ((Real.exp ε - 1) * x₂ + 1) := by
  have hd₁ : 0 < (Real.exp ε - 1) * x₁ + 1 := by
    have := one_add_mul_exp_sub_one_pos hε hx₁; linarith
  have hd₂ : 0 < (Real.exp ε - 1) * x₂ + 1 := by
    have := one_add_mul_exp_sub_one_pos hε hx₂; linarith
  exact mul_pos hd₁ hd₂

private lemma branch0_antitone {ε x₁ x₂ : ℝ} (hε : 0 ≤ ε) (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂)
    (hle : x₁ ≤ x₂) :
    linearFractionalFn 0 (Real.exp ε) (Real.exp ε - 1) 1 x₂ ≤
      linearFractionalFn 0 (Real.exp ε) (Real.exp ε - 1) 1 x₁ := by
  have hdet : (0 : ℝ) * 1 - (Real.exp ε - 1) * Real.exp ε ≤ 0 := by
    nlinarith [Real.exp_pos ε, sub_nonneg.mpr (Real.one_le_exp hε)]
  exact linearFractionalFn_le_of_det_nonpos hdet (denom_prod_pos hε hx₁ hx₂) hle

private lemma branch1_monotone {α δTilde ε x₁ x₂ : ℝ} (hε : 0 ≤ ε)
    (hbr : 0 ≤ Real.exp α - 1 - δTilde * (Real.exp ε - 1))
    (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) (hle : x₁ ≤ x₂) :
    linearFractionalFn (Real.exp α * (Real.exp ε - 1)) (1 + δTilde * (Real.exp ε - 1))
        (Real.exp ε - 1) 1 x₁ ≤
      linearFractionalFn (Real.exp α * (Real.exp ε - 1)) (1 + δTilde * (Real.exp ε - 1))
        (Real.exp ε - 1) 1 x₂ := by
  have hdet : 0 ≤ Real.exp α * (Real.exp ε - 1) * 1 -
      (Real.exp ε - 1) * (1 + δTilde * (Real.exp ε - 1)) := by
    have hfac : Real.exp α * (Real.exp ε - 1) * 1 -
        (Real.exp ε - 1) * (1 + δTilde * (Real.exp ε - 1)) =
        (Real.exp ε - 1) * (Real.exp α - 1 - δTilde * (Real.exp ε - 1)) := by ring
    rw [hfac]; exact mul_nonneg (sub_nonneg.mpr (Real.one_le_exp hε)) hbr
  exact linearFractionalFn_le_of_det_nonneg hdet (denom_prod_pos hε hx₁ hx₂) hle

private lemma branch1_antitone {α δTilde ε x₁ x₂ : ℝ} (hε : 0 ≤ ε)
    (hbr : Real.exp α - 1 - δTilde * (Real.exp ε - 1) ≤ 0)
    (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) (hle : x₁ ≤ x₂) :
    linearFractionalFn (Real.exp α * (Real.exp ε - 1)) (1 + δTilde * (Real.exp ε - 1))
        (Real.exp ε - 1) 1 x₂ ≤
      linearFractionalFn (Real.exp α * (Real.exp ε - 1)) (1 + δTilde * (Real.exp ε - 1))
        (Real.exp ε - 1) 1 x₁ := by
  have hdet : Real.exp α * (Real.exp ε - 1) * 1 -
      (Real.exp ε - 1) * (1 + δTilde * (Real.exp ε - 1)) ≤ 0 := by
    have hfac : Real.exp α * (Real.exp ε - 1) * 1 -
        (Real.exp ε - 1) * (1 + δTilde * (Real.exp ε - 1)) =
        (Real.exp ε - 1) * (Real.exp α - 1 - δTilde * (Real.exp ε - 1)) := by ring
    rw [hfac]; exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (Real.one_le_exp hε)) hbr
  exact linearFractionalFn_le_of_det_nonpos hdet (denom_prod_pos hε hx₁ hx₂) hle

private lemma branch2_antitone {γ δHat ε x₁ x₂ : ℝ} (hγ : 0 < γ) (hε : 0 ≤ ε)
    (hδHat : 0 ≤ δHat) (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) (hle : x₁ ≤ x₂) :
    linearFractionalFn (Real.exp (-γ) * (Real.exp ε - 1))
        (1 + Real.exp (-γ) * (Real.exp γ + δHat - 1) * (Real.exp ε - 1))
        (Real.exp ε - 1) 1 x₂ ≤
      linearFractionalFn (Real.exp (-γ) * (Real.exp ε - 1))
        (1 + Real.exp (-γ) * (Real.exp γ + δHat - 1) * (Real.exp ε - 1))
        (Real.exp ε - 1) 1 x₁ := by
  have hexp_ge : 0 ≤ Real.exp ε - 1 := sub_nonneg.mpr (Real.one_le_exp hε)
  have hG_gt : 0 < Real.exp γ - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hγ)
  have hdet : Real.exp (-γ) * (Real.exp ε - 1) * 1 -
      (Real.exp ε - 1) *
        (1 + Real.exp (-γ) * (Real.exp γ + δHat - 1) * (Real.exp ε - 1)) ≤ 0 := by
    have hinv : Real.exp (-γ) * Real.exp γ = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hfac : Real.exp (-γ) * (Real.exp ε - 1) * 1 -
        (Real.exp ε - 1) * (1 + Real.exp (-γ) * (Real.exp γ + δHat - 1) * (Real.exp ε - 1)) =
        -(Real.exp (-γ) * (Real.exp ε - 1) *
          (Real.exp ε * (Real.exp γ - 1) + δHat * (Real.exp ε - 1))) := by
      calc
        Real.exp (-γ) * (Real.exp ε - 1) * 1 -
            (Real.exp ε - 1) * (1 + Real.exp (-γ) * (Real.exp γ + δHat - 1) * (Real.exp ε - 1)) =
            Real.exp (-γ) * (Real.exp ε - 1) -
              (Real.exp ε - 1) * (Real.exp (-γ) * Real.exp γ +
                Real.exp (-γ) * (Real.exp γ + δHat - 1) * (Real.exp ε - 1)) := by rw [hinv]; ring
        _ = _ := by ring
    rw [hfac]
    have hinner : 0 ≤ Real.exp ε * (Real.exp γ - 1) + δHat * (Real.exp ε - 1) :=
      add_nonneg (mul_nonneg (Real.exp_pos ε).le hG_gt.le) (mul_nonneg hδHat hexp_ge)
    linarith [mul_nonneg (mul_nonneg (Real.exp_pos (-γ)).le hexp_ge) hinner]
  exact linearFractionalFn_le_of_det_nonpos hdet (denom_prod_pos hε hx₁ hx₂) hle

private lemma upperFn_le_one_add_deltaTilde {α γ δTilde δHat ε g' : ℝ}
    (hε : 0 ≤ ε) (hg' : 0 ≤ g') (hbr : Real.exp α - 1 - δTilde * (Real.exp ε - 1) ≤ 0) :
    fixedSubsetUpperFn α γ δTilde δHat ε g' ≤ 1 + δTilde * (Real.exp ε - 1) := by
  have h1 : fixedSubsetUpperFn α γ δTilde δHat ε g' ≤
      (1 + (Real.exp α * g' + δTilde) * (Real.exp ε - 1)) / (1 + g' * (Real.exp ε - 1)) :=
    fixedSubsetUpperFn_le_of_upperG_le hε hg' (le_trans (min_le_right _ _) (min_le_left _ _))
  rw [branch1_eq] at h1
  calc
    fixedSubsetUpperFn α γ δTilde δHat ε g' ≤
        linearFractionalFn (Real.exp α * (Real.exp ε - 1))
          (1 + δTilde * (Real.exp ε - 1)) (Real.exp ε - 1) 1 g' := h1
    _ ≤ linearFractionalFn (Real.exp α * (Real.exp ε - 1))
          (1 + δTilde * (Real.exp ε - 1)) (Real.exp ε - 1) 1 0 :=
      branch1_antitone hε hbr le_rfl hg' hg'
    _ = 1 + δTilde * (Real.exp ε - 1) := by simp [linearFractionalFn_apply]

/-- Global upper bound for the fixed-subset one-dimensional relaxation: for $\alpha > 0$,
$\gamma > 0$, $\varepsilon \ge 0$, $\tilde{\delta} \le 1$, $\hat{\delta} \ge 0$, and $g' \ge 0$,
`fixedSubsetUpperFn α γ δTilde δHat ε g' ≤ fixedSubsetOptVal α γ δTilde δHat ε`. -/
theorem fixedSubsetUpperFn_le_fixedSubsetOptVal {α γ δTilde δHat ε g' : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hε : 0 ≤ ε)
    (hδTilde1 : δTilde ≤ 1) (hδHat0 : 0 ≤ δHat) (hg' : 0 ≤ g') :
    fixedSubsetUpperFn α γ δTilde δHat ε g' ≤ fixedSubsetOptVal α γ δTilde δHat ε := by
  set gInt : ℝ := fixedSubsetIntersectGPrime α γ δTilde δHat
  set gSat : ℝ := (1 - δTilde) / Real.exp α
  have hgSat_nonneg : 0 ≤ gSat := div_nonneg (sub_nonneg.mpr hδTilde1) (Real.exp_pos α).le
  have hle0 : fixedSubsetUpperFn α γ δTilde δHat ε g' ≤
      linearFractionalFn 0 (Real.exp ε) (Real.exp ε - 1) 1 g' := by
    rw [← branch0_eq]; exact fixedSubsetUpperFn_le_of_upperG_le hε hg' (min_le_left _ _)
  have hle1 : fixedSubsetUpperFn α γ δTilde δHat ε g' ≤
      linearFractionalFn (Real.exp α * (Real.exp ε - 1)) (1 + δTilde * (Real.exp ε - 1))
        (Real.exp ε - 1) 1 g' := by
    rw [← branch1_eq]
    exact fixedSubsetUpperFn_le_of_upperG_le hε hg'
      (le_trans (min_le_right _ _) (min_le_left _ _))
  have hle2 : fixedSubsetUpperFn α γ δTilde δHat ε g' ≤
      linearFractionalFn (Real.exp (-γ) * (Real.exp ε - 1))
        (1 + Real.exp (-γ) * (Real.exp γ + δHat - 1) * (Real.exp ε - 1))
        (Real.exp ε - 1) 1 g' := by
    rw [← branch2_eq]
    exact fixedSubsetUpperFn_le_of_upperG_le hε hg'
      (le_trans (min_le_right _ _) (min_le_right _ _))
  rw [fixedSubsetOptVal_apply]
  by_cases h1 : gInt ≤ 0
  · simp only [gInt] at h1; simp only [h1, ↓reduceIte]
    calc
      fixedSubsetUpperFn α γ δTilde δHat ε g' ≤ _ := hle2
      _ ≤ linearFractionalFn (Real.exp (-γ) * (Real.exp ε - 1))
            (1 + Real.exp (-γ) * (Real.exp γ + δHat - 1) * (Real.exp ε - 1))
            (Real.exp ε - 1) 1 0 := branch2_antitone hγ hε hδHat0 le_rfl hg' hg'
      _ = 1 + Real.exp (-γ) * (Real.exp γ + δHat - 1) * (Real.exp ε - 1) := by
          simp [linearFractionalFn_apply]
  · have h1_pos : 0 < gInt := lt_of_not_ge h1
    simp only [gInt] at h1; simp only [h1, ↓reduceIte]
    by_cases h2 : gInt ≤ gSat
    · simp only [gInt, gSat] at h2; simp only [h2, ↓reduceIte]
      by_cases hbr : Real.exp α - 1 - δTilde * (Real.exp ε - 1) < 0
      · simp only [hbr, ↓reduceIte]; exact upperFn_le_one_add_deltaTilde hε hg' hbr.le
      · simp only [hbr, ↓reduceIte]
        rw [← case2_ratio_eq_linearBound1 (add_pos hα hγ).ne']
        rcases le_total g' gInt with hle | hge
        · rw [branch1_eq]
          exact le_trans hle1 (branch1_monotone hε (not_lt.mp hbr) hg' h1_pos.le hle)
        · rw [linearBound1_eq_linearBound2_at_intersect (add_pos hα hγ).ne', branch2_eq]
          exact le_trans hle2 (branch2_antitone hγ hε hδHat0 h1_pos.le hg' hge)
    · simp only [gInt, gSat] at h2; simp only [h2, ↓reduceIte]
      by_cases hbr : Real.exp α - 1 - δTilde * (Real.exp ε - 1) < 0
      · simp only [hbr, ↓reduceIte]; exact upperFn_le_one_add_deltaTilde hε hg' hbr.le
      · simp only [hbr, ↓reduceIte]
        rw [← case3_ratio_eq_sat α δTilde ε]
        rcases le_total g' gSat with hle | hge
        · have hsat_eq : Real.exp α * gSat + δTilde = 1 := by
            simp only [gSat]; field_simp [(Real.exp_pos α).ne']; ring
          have hrhs : (1 + (1 : ℝ) * (Real.exp ε - 1)) / (1 + gSat * (Real.exp ε - 1)) =
              linearFractionalFn (Real.exp α * (Real.exp ε - 1))
                (1 + δTilde * (Real.exp ε - 1)) (Real.exp ε - 1) 1 gSat := by
            rw [← branch1_eq, hsat_eq]
          rw [hrhs]
          exact le_trans hle1 (branch1_monotone hε (not_lt.mp hbr) hg' hgSat_nonneg hle)
        · rw [branch0_eq]
          exact le_trans hle0 (branch0_antitone hε hgSat_nonneg hg' hge)

private lemma upperFn_zero_of_intersect_pos {α γ δTilde δHat ε : ℝ}
    (hαγ : 0 < α + γ) (hδTilde1 : δTilde ≤ 1)
    (hpos : 0 < fixedSubsetIntersectGPrime α γ δTilde δHat) :
    fixedSubsetUpperFn α γ δTilde δHat ε 0 = 1 + δTilde * (Real.exp ε - 1) := by
  rw [fixedSubsetUpperFn_apply, fixedSubsetUpperG_apply]
  have h12 : Real.exp α * 0 + δTilde ≤ (Real.exp γ + δHat + 0 - 1) / Real.exp γ :=
    (linearBound1_le_linearBound2_iff hαγ).mpr hpos.le
  rw [min_eq_left h12, mul_zero, zero_add, min_eq_right hδTilde1]
  simp

/-- Exact attainability of `fixedSubsetOptVal` on $[0, 1]$: for $\alpha > 0$, $\gamma > 0$,
$\tilde{\delta} \in [0, 1]$, and $\hat{\delta} \le 1$, there exists $g' \in [0, 1]$ achieving
`fixedSubsetUpperFn α γ δTilde δHat ε g' = fixedSubsetOptVal α γ δTilde δHat ε`. -/
theorem exists_fixedSubsetUpperFn_eq_fixedSubsetOptVal {α γ δTilde δHat ε : ℝ}
    (hα : 0 < α) (hγ : 0 < γ)
    (hδTilde0 : 0 ≤ δTilde) (hδTilde1 : δTilde ≤ 1) (hδHat1 : δHat ≤ 1) :
    ∃ g' : ℝ, 0 ≤ g' ∧ g' ≤ 1 ∧
      fixedSubsetUpperFn α γ δTilde δHat ε g' = fixedSubsetOptVal α γ δTilde δHat ε := by
  set gInt : ℝ := fixedSubsetIntersectGPrime α γ δTilde δHat
  set gSat : ℝ := (1 - δTilde) / Real.exp α
  have hA_gt : 1 < Real.exp α := Real.one_lt_exp_iff.mpr hα
  have hA_pos : 0 < Real.exp α := Real.exp_pos α
  have hgSat_nonneg : 0 ≤ gSat := div_nonneg (sub_nonneg.mpr hδTilde1) hA_pos.le
  have hgSat_le_one : gSat ≤ 1 := by rw [div_le_one hA_pos]; linarith
  by_cases h1 : gInt ≤ 0
  · refine ⟨0, le_rfl, zero_le_one, ?_⟩
    rw [fixedSubsetOptVal_apply, fixedSubsetUpperFn_apply, fixedSubsetUpperG_apply]
    simp only [gInt] at h1; simp only [h1, ↓reduceIte]
    have h21 : (Real.exp γ + δHat + 0 - 1) / Real.exp γ ≤ Real.exp α * 0 + δTilde :=
      (linearBound2_le_linearBound1_iff (add_pos hα hγ)).mpr h1
    have h2_le1 : (Real.exp γ + δHat + 0 - 1) / Real.exp γ ≤ 1 := by
      rw [div_le_one (Real.exp_pos γ)]; linarith
    rw [min_eq_right h21, min_eq_right h2_le1]
    simp only [zero_mul, add_zero, div_one]
    rw [div_eq_mul_inv, ← Real.exp_neg]; ring
  · have h1_pos : 0 < gInt := lt_of_not_ge h1
    by_cases h2 : gInt ≤ gSat
    · by_cases hbr : Real.exp α - 1 - δTilde * (Real.exp ε - 1) < 0
      · refine ⟨0, le_rfl, zero_le_one, ?_⟩
        rw [fixedSubsetOptVal_apply]
        simp only [gInt, gSat] at h1 h2; simp only [h1, h2, hbr, ↓reduceIte]
        exact upperFn_zero_of_intersect_pos (add_pos hα hγ) hδTilde1 h1_pos
      · refine ⟨gInt, h1_pos.le, le_trans h2 hgSat_le_one, ?_⟩
        rw [fixedSubsetOptVal_apply, fixedSubsetUpperFn_apply, fixedSubsetUpperG_apply]
        simp only [gInt, gSat] at h1 h2; simp only [h1, h2, hbr, ↓reduceIte]
        have heq12 := linearBound1_eq_linearBound2_at_intersect (δTilde := δTilde) (δHat := δHat)
          (add_pos hα hγ).ne'
        have h1_le1 : Real.exp α * gInt + δTilde ≤ 1 := by
          have := (le_div_iff₀ hA_pos).mp h2; linarith
        rw [← heq12, min_self, min_eq_right h1_le1]
        exact case2_ratio_eq_linearBound1 (add_pos hα hγ).ne'
    · have h2_lt : gSat < gInt := lt_of_not_ge h2
      by_cases hbr : Real.exp α - 1 - δTilde * (Real.exp ε - 1) < 0
      · refine ⟨0, le_rfl, zero_le_one, ?_⟩
        rw [fixedSubsetOptVal_apply]
        simp only [gInt, gSat] at h1 h2; simp only [h1, h2, hbr, ↓reduceIte]
        exact upperFn_zero_of_intersect_pos (add_pos hα hγ) hδTilde1 h1_pos
      · refine ⟨gSat, hgSat_nonneg, hgSat_le_one, ?_⟩
        rw [fixedSubsetOptVal_apply, fixedSubsetUpperFn_apply, fixedSubsetUpperG_apply]
        simp only [gInt, gSat] at h1 h2; simp only [h1, h2, hbr, ↓reduceIte]
        have h12 : Real.exp α * gSat + δTilde ≤ (Real.exp γ + δHat + gSat - 1) / Real.exp γ :=
          (linearBound1_le_linearBound2_iff (add_pos hα hγ)).mpr h2_lt.le
        have hsat_eq : Real.exp α * gSat + δTilde = 1 := by
          simp only [gSat]; field_simp [hA_pos.ne']; ring
        rw [min_eq_left h12, hsat_eq, min_self]
        exact case3_ratio_eq_sat α δTilde ε

end FixedSubsetRelaxation

/-! ### Monotonicity of $V$ and $V^\star$ in $(\tilde{\delta}, \hat{\delta})$ -/

section SlackMonotonicity

/-- Pointwise monotonicity of `fixedSubsetUpperFn` in both aggregate slack parameters
$(\tilde{\delta}, \hat{\delta})$ for $\varepsilon \ge 0$ and $g' \ge 0$. -/
theorem fixedSubsetUpperFn_mono_deltas {α γ δTilde₁ δTilde₂ δHat₁ δHat₂ ε g' : ℝ}
    (hε : 0 ≤ ε) (hg' : 0 ≤ g') (hδTilde : δTilde₁ ≤ δTilde₂) (hδHat : δHat₁ ≤ δHat₂) :
    fixedSubsetUpperFn α γ δTilde₁ δHat₁ ε g' ≤ fixedSubsetUpperFn α γ δTilde₂ δHat₂ ε g' := by
  have hg_mono : fixedSubsetUpperG α γ δTilde₁ δHat₁ g' ≤
      fixedSubsetUpperG α γ δTilde₂ δHat₂ g' := by
    rw [fixedSubsetUpperG_apply, fixedSubsetUpperG_apply]
    exact min_le_min_left 1 (min_le_min (by linarith)
      (div_le_div_of_nonneg_right (by linarith) (Real.exp_pos γ).le))
  exact fixedSubsetUpperFn_le_of_upperG_le hε hg' hg_mono

/-- Monotonicity of the fixed-subset optimal value `fixedSubsetOptVal` in both aggregate slack
parameters $(\tilde{\delta}, \hat{\delta}) \in [0, 1]^2$. -/
theorem fixedSubsetOptVal_mono_deltas {α γ δTilde₁ δTilde₂ δHat₁ δHat₂ ε : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hε : 0 ≤ ε)
    (hδTilde₁_nonneg : 0 ≤ δTilde₁) (hδTilde : δTilde₁ ≤ δTilde₂) (hδTilde₂_le : δTilde₂ ≤ 1)
    (hδHat₁_nonneg : 0 ≤ δHat₁) (hδHat : δHat₁ ≤ δHat₂) (hδHat₂_le : δHat₂ ≤ 1) :
    fixedSubsetOptVal α γ δTilde₁ δHat₁ ε ≤ fixedSubsetOptVal α γ δTilde₂ δHat₂ ε := by
  obtain ⟨g', hg'_nonneg, _, hg'_eq⟩ :=
    exists_fixedSubsetUpperFn_eq_fixedSubsetOptVal hα hγ
      hδTilde₁_nonneg (le_trans hδTilde hδTilde₂_le) (le_trans hδHat hδHat₂_le)
  calc
    fixedSubsetOptVal α γ δTilde₁ δHat₁ ε =
        fixedSubsetUpperFn α γ δTilde₁ δHat₁ ε g' := hg'_eq.symm
    _ ≤ fixedSubsetUpperFn α γ δTilde₂ δHat₂ ε g' :=
        fixedSubsetUpperFn_mono_deltas hε hg'_nonneg hδTilde hδHat
    _ ≤ fixedSubsetOptVal α γ δTilde₂ δHat₂ ε :=
        fixedSubsetUpperFn_le_fixedSubsetOptVal hα hγ hε
          hδTilde₂_le (le_trans hδHat₁_nonneg hδHat) hg'_nonneg

end SlackMonotonicity

/-! ### Sparse $(\alpha, \gamma, \delta)$ CPL Upper Bound and Exact Attainability -/

section SparseAlphaGammaDeltaTheorem

/-- Diagonal evaluation of `fixedSubsetOptVal`: when $\tilde{\delta} = \hat{\delta} = \delta \in
[0, 1]$, `fixedSubsetOptVal α γ δ δ ε` equals $\exp(\mathrm{alphaGammaDeltaCPL}(\alpha, \gamma,
\delta, \varepsilon))$. -/
theorem fixedSubsetOptVal_diag_eq_exp_alphaGammaDeltaCPL {α γ δ ε : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hε : 0 ≤ ε) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    fixedSubsetOptVal α γ δ δ ε = Real.exp (alphaGammaDeltaCPL α γ δ ε) := by
  have hexp_ge : 0 ≤ Real.exp ε - 1 := sub_nonneg.mpr (Real.one_le_exp hε)
  rcases hδ1.eq_or_lt with rfl | hδ_lt
  · have hgInt0 : fixedSubsetIntersectGPrime α γ 1 1 = 0 := by
      rw [fixedSubsetIntersectGPrime_diag, optGPrime_apply]; ring
    rw [fixedSubsetOptVal_apply]; simp only [hgInt0, le_rfl, ↓reduceIte]
    have hinv : Real.exp (-γ) * Real.exp γ = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hlhs : 1 + Real.exp (-γ) * (Real.exp γ + 1 - 1) * (Real.exp ε - 1) = Real.exp ε := by
      calc
        1 + Real.exp (-γ) * (Real.exp γ + 1 - 1) * (Real.exp ε - 1) =
            1 + (Real.exp (-γ) * Real.exp γ) * (Real.exp ε - 1) := by ring
        _ = Real.exp ε := by rw [hinv]; ring
    rw [hlhs]
    by_cases hbr : Real.exp α - 1 - 1 * (Real.exp ε - 1) < 0
    · rw [alphaGammaDeltaCPL_of_lt hbr]
      have harg : (1 : ℝ) + 1 * (Real.exp ε - 1) = Real.exp ε := by ring
      rw [harg, Real.exp_log (Real.exp_pos ε)]
    · rw [alphaGammaDeltaCPL_eq_altRep hα hγ (not_lt.mp hbr)]
      have hopt0 : optGPrime α γ 1 = 0 := by simp [optGPrime_apply]
      rw [hopt0]
      have harg : (1 + (Real.exp α * 0 + 1) * (Real.exp ε - 1)) /
          (1 + 0 * (Real.exp ε - 1)) = Real.exp ε := by ring
      rw [harg, Real.exp_log (Real.exp_pos ε)]
  · have hA_gt : 0 < Real.exp α - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hα)
    have hG_gt : 0 < Real.exp γ - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hγ)
    have hD_pos : 0 < Real.exp (α + γ) - 1 :=
      sub_pos.mpr (Real.one_lt_exp_iff.mpr (add_pos hα hγ))
    have h1mδ : 0 < 1 - δ := sub_pos.mpr hδ_lt
    have hopt_pos : 0 < optGPrime α γ δ := by
      rw [optGPrime_apply]; exact div_pos (mul_pos hG_gt h1mδ) hD_pos
    have hopt_le : optGPrime α γ δ ≤ (1 - δ) / Real.exp α := by
      have hdiff : (1 - δ) / Real.exp α - optGPrime α γ δ =
          (Real.exp α - 1) * (1 - δ) / (Real.exp α * (Real.exp (α + γ) - 1)) := by
        rw [optGPrime_apply]
        field_simp [(Real.exp_pos α).ne', hD_pos.ne']
        rw [Real.exp_add]; ring
      have hnonneg : 0 ≤ (1 - δ) / Real.exp α - optGPrime α γ δ := by
        rw [hdiff]
        exact div_nonneg (mul_nonneg hA_gt.le h1mδ.le) (mul_nonneg (Real.exp_pos α).le hD_pos.le)
      linarith
    have hnot_le0 : ¬ fixedSubsetIntersectGPrime α γ δ δ ≤ 0 := by
      rw [fixedSubsetIntersectGPrime_diag]; exact not_le.mpr hopt_pos
    have hle_sat : fixedSubsetIntersectGPrime α γ δ δ ≤ (1 - δ) / Real.exp α := by
      rw [fixedSubsetIntersectGPrime_diag]; exact hopt_le
    rw [fixedSubsetOptVal_apply]; simp only [hnot_le0, hle_sat, ↓reduceIte]
    by_cases hbr : Real.exp α - 1 - δ * (Real.exp ε - 1) < 0
    · simp only [hbr, ↓reduceIte]; rw [alphaGammaDeltaCPL_of_lt hbr]
      exact (Real.exp_log (by linarith [mul_nonneg hδ0 hexp_ge])).symm
    · have hbr_ge : 0 ≤ Real.exp α - 1 - δ * (Real.exp ε - 1) := not_lt.mp hbr
      simp only [hbr, ↓reduceIte]
      rw [← case2_ratio_eq_linearBound1 (add_pos hα hγ).ne',
        fixedSubsetIntersectGPrime_diag, alphaGammaDeltaCPL_eq_altRep hα hγ hbr_ge]
      have hnum_pos : 0 < 1 + (Real.exp α * optGPrime α γ δ + δ) * (Real.exp ε - 1) := by
        have h1 : 0 ≤ Real.exp α * optGPrime α γ δ + δ :=
          add_nonneg (mul_nonneg (Real.exp_pos α).le hopt_pos.le) hδ0
        linarith [mul_nonneg h1 hexp_ge]
      exact (Real.exp_log (div_pos hnum_pos (one_add_mul_exp_sub_one_pos hε hopt_pos.le))).symm

variable {XHat : Type*}

/-- Upper bound `sparseDeltaParam G G' ≤ 1` for probability distributions $G, G'$. -/
lemma sparseDeltaParam_le_one [Fintype XHat] {G G' : XHat → ℝ}
    (hG : IsProbDist G) (hG' : IsProbDist G') : sparseDeltaParam G G' ≤ 1 := by
  rw [sparseDeltaParam_apply]
  refine max_le ?_ ?_
  · exact le_trans (Finset.sum_le_sum fun i _ ↦ tildeDeltaVec_le (hG.nonneg i)) hG.sum_eq_one.le
  · exact le_trans (Finset.sum_le_sum fun i _ ↦ hatDeltaVec_le (hG'.nonneg i)) hG'.sum_eq_one.le

/-- Subset-level sparse CPL upper bound: for any probability distributions $G, G'$ satisfying the
slack-relaxed likelihood-ratio bounds with aggregate slack at most $\delta \in [0, 1]$, every
subset objective `cplObjective S G G' ε` is bounded by
$\exp(\mathrm{alphaGammaDeltaCPL}(\alpha, \gamma, \delta, \varepsilon))$. -/
theorem cplObjective_le_exp_alphaGammaDeltaCPL [Fintype XHat]
    {G G' δTilde δHat : XHat → ℝ} {α γ δ ε : ℝ}
    (hG : IsProbDist G) (hG' : IsProbDist G')
    (hα : 0 < α) (hγ : 0 < γ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hε : 0 ≤ ε)
    (hδTilde_nonneg : ∀ i, 0 ≤ δTilde i) (hδHat_nonneg : ∀ i, 0 ≤ δHat i)
    (hδTilde_sum : ∑ i : XHat, δTilde i ≤ δ) (hδHat_sum : ∑ i : XHat, δHat i ≤ δ)
    (hG_le : ∀ i, G i ≤ Real.exp α * G' i + δTilde i)
    (hG'_le : ∀ i, G' i ≤ Real.exp γ * G i + δHat i)
    (S : Finset XHat) :
    cplObjective S G G' ε ≤ Real.exp (alphaGammaDeltaCPL α γ δ ε) := by
  classical
  let g : ℝ := ∑ i ∈ S, G i
  let g' : ℝ := ∑ i ∈ S, G' i
  let dTilde : ℝ := ∑ i ∈ S, δTilde i
  let dHat : ℝ := ∑ i ∈ Finset.univ \ S, δHat i
  have hg'_nonneg : 0 ≤ g' := hG'.sum_finset_nonneg S
  have hdTilde_nonneg : 0 ≤ dTilde := Finset.sum_nonneg fun i _ ↦ hδTilde_nonneg i
  have hdHat_nonneg : 0 ≤ dHat := Finset.sum_nonneg fun i _ ↦ hδHat_nonneg i
  have hdTilde_le : dTilde ≤ δ :=
    le_trans (Finset.sum_le_univ_sum_of_nonneg hδTilde_nonneg) hδTilde_sum
  have hdHat_le : dHat ≤ δ :=
    le_trans (Finset.sum_le_univ_sum_of_nonneg hδHat_nonneg) hδHat_sum
  have hg_le1 : g ≤ Real.exp α * g' + dTilde := by
    calc
      g ≤ ∑ i ∈ S, (Real.exp α * G' i + δTilde i) := Finset.sum_le_sum fun i _ ↦ hG_le i
      _ = Real.exp α * g' + dTilde := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hg_le2 : g ≤ (Real.exp γ + dHat + g' - 1) / Real.exp γ := by
    have hcompl_G : ∑ i ∈ Finset.univ \ S, G i = 1 - g := by
      have hs := Finset.sum_sdiff (s₁ := S) (s₂ := Finset.univ) (f := G) (Finset.subset_univ S)
      linarith [hG.sum_eq_one]
    have hcompl_G' : ∑ i ∈ Finset.univ \ S, G' i = 1 - g' := by
      have hs := Finset.sum_sdiff (s₁ := S) (s₂ := Finset.univ) (f := G') (Finset.subset_univ S)
      linarith [hG'.sum_eq_one]
    have hsum_compl : 1 - g' ≤ Real.exp γ * (1 - g) + dHat := by
      calc
        1 - g' = ∑ i ∈ Finset.univ \ S, G' i := hcompl_G'.symm
        _ ≤ ∑ i ∈ Finset.univ \ S, (Real.exp γ * G i + δHat i) :=
          Finset.sum_le_sum fun i _ ↦ hG'_le i
        _ = Real.exp γ * (1 - g) + dHat := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, hcompl_G]
    rw [le_div_iff₀ (Real.exp_pos γ)]; linarith
  have hg_le_upper : g ≤ fixedSubsetUpperG α γ dTilde dHat g' :=
    le_min (hG.sum_finset_le_one S) (le_min hg_le1 hg_le2)
  have hobj_le : cplObjective S G G' ε ≤ fixedSubsetUpperFn α γ dTilde dHat ε g' := by
    rw [cplObjective_eq_linearFractional hG hG', fixedSubsetUpperFn_apply]
    have hden_eq : 1 + (Real.exp ε - 1) * g' = 1 + g' * (Real.exp ε - 1) := by ring
    change (1 + (Real.exp ε - 1) * g) / (1 + (Real.exp ε - 1) * g') ≤ _
    rw [hden_eq]
    refine div_le_div_of_nonneg_right ?_ (one_add_mul_exp_sub_one_pos hε hg'_nonneg).le
    linarith [mul_le_mul_of_nonneg_right hg_le_upper (sub_nonneg.mpr (Real.one_le_exp hε))]
  calc
    cplObjective S G G' ε ≤ fixedSubsetUpperFn α γ dTilde dHat ε g' := hobj_le
    _ ≤ fixedSubsetOptVal α γ dTilde dHat ε :=
        fixedSubsetUpperFn_le_fixedSubsetOptVal hα hγ hε
          (le_trans hdTilde_le hδ1) hdHat_nonneg hg'_nonneg
    _ ≤ fixedSubsetOptVal α γ δ δ ε :=
        fixedSubsetOptVal_mono_deltas hα hγ hε
          hdTilde_nonneg hdTilde_le hδ1 hdHat_nonneg hdHat_le hδ1
    _ = Real.exp (alphaGammaDeltaCPL α γ δ ε) :=
        fixedSubsetOptVal_diag_eq_exp_alphaGammaDeltaCPL hα hγ hε hδ0 hδ1

/-- Pairwise sparse CPL upper bound: under the slack-relaxed likelihood-ratio constraints with
aggregate slack at most $\delta \in [0, 1]$,
`pairwiseCPL G G' ε ≤ alphaGammaDeltaCPL α γ δ ε`. -/
theorem pairwiseCPL_le_alphaGammaDeltaCPL [Fintype XHat]
    {G G' δTilde δHat : XHat → ℝ} {α γ δ ε : ℝ}
    (hG : IsProbDist G) (hG' : IsProbDist G')
    (hα : 0 < α) (hγ : 0 < γ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hε : 0 ≤ ε)
    (hδTilde_nonneg : ∀ i, 0 ≤ δTilde i) (hδHat_nonneg : ∀ i, 0 ≤ δHat i)
    (hδTilde_sum : ∑ i : XHat, δTilde i ≤ δ) (hδHat_sum : ∑ i : XHat, δHat i ≤ δ)
    (hG_le : ∀ i, G i ≤ Real.exp α * G' i + δTilde i)
    (hG'_le : ∀ i, G' i ≤ Real.exp γ * G i + δHat i) :
    pairwiseCPL G G' ε ≤ alphaGammaDeltaCPL α γ δ ε := by
  have hmax_le : maxCplObjective G G' ε ≤ Real.exp (alphaGammaDeltaCPL α γ δ ε) :=
    Finset.sup'_le Finset.univ_nonempty _ fun S _ ↦
      cplObjective_le_exp_alphaGammaDeltaCPL hG hG' hα hγ hδ0 hδ1 hε
        hδTilde_nonneg hδHat_nonneg hδTilde_sum hδHat_sum hG_le hG'_le S
  calc
    pairwiseCPL G G' ε = Real.log (maxCplObjective G G' ε) := rfl
    _ ≤ Real.log (Real.exp (alphaGammaDeltaCPL α γ δ ε)) :=
        Real.log_le_log (maxCplObjective_pos hG hG' ε) hmax_le
    _ = alphaGammaDeltaCPL α γ δ ε := Real.log_exp _

/-- Direct specialization of the sparse CPL upper bound to the canonical sparsity parameters
`sparseAlphaParam G G'`, `sparseGammaParam G G'`, and `sparseDeltaParam G G'`. -/
theorem pairwiseCPL_le_sparse_alphaGammaDeltaCPL [Fintype XHat] [Nonempty XHat]
    {G G' : XHat → ℝ} {ε : ℝ}
    (hG : IsProbDist G) (hG' : IsProbDist G')
    (hpos : ∃ j : XHat, 0 < G j ∧ 0 < G' j)
    (hα : 0 < sparseAlphaParam G G') (hγ : 0 < sparseGammaParam G G') (hε : 0 ≤ ε) :
    pairwiseCPL G G' ε ≤
      alphaGammaDeltaCPL (sparseAlphaParam G G') (sparseGammaParam G G')
        (sparseDeltaParam G G') ε :=
  pairwiseCPL_le_alphaGammaDeltaCPL hG hG' hα hγ
    (sparseDeltaParam_nonneg hG) (sparseDeltaParam_le_one hG hG') hε
    (fun i ↦ tildeDeltaVec_nonneg (hG.nonneg i))
    (fun i ↦ hatDeltaVec_nonneg (hG'.nonneg i))
    (le_max_left _ _) (le_max_right _ _)
    (fun i ↦ le_exp_sparseAlphaParam_mul_add_tildeDeltaVec (hG'.nonneg i) hpos)
    (fun i ↦ le_exp_sparseGammaParam_mul_add_hatDeltaVec (hG.nonneg i) hpos)

private lemma exists_probDist_eq_alphaGammaDeltaCPL_branch1 {α γ δ ε : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hε : 0 ≤ ε)
    (hval : alphaGammaDeltaCPL α γ δ ε = Real.log (1 + δ * (Real.exp ε - 1))) :
    ∃ (G G' : Fin 4 → ℝ),
      IsProbDist G ∧ IsProbDist G' ∧
      (∀ i, 0 ≤ tildeDeltaVec G G' i) ∧
      (∀ i, 0 ≤ hatDeltaVec G G' i) ∧
      (∑ i : Fin 4, tildeDeltaVec G G' i = δ) ∧
      (∑ i : Fin 4, hatDeltaVec G G' i = δ) ∧
      sparseDeltaParam G G' = δ ∧
      (∀ i, G i ≤ Real.exp α * G' i + tildeDeltaVec G G' i) ∧
      (∀ i, G' i ≤ Real.exp γ * G i + hatDeltaVec G G' i) ∧
      pairwiseCPL G G' ε = alphaGammaDeltaCPL α γ δ ε := by
  let G : Fin 4 → ℝ := ![δ, 0, 0, 1 - δ]
  let G' : Fin 4 → ℝ := ![0, 0, δ, 1 - δ]
  have h1mδ : 0 ≤ 1 - δ := sub_nonneg.mpr hδ1
  have hG : IsProbDist G := by
    rw [isProbDist_iff]
    refine ⟨fun i ↦ by fin_cases i <;> simp [G, hδ0, h1mδ], by simp [Fin.sum_univ_four, G]⟩
  have hG' : IsProbDist G' := by
    rw [isProbDist_iff]
    refine ⟨fun i ↦ by fin_cases i <;> simp [G', hδ0, h1mδ], by simp [Fin.sum_univ_four, G']⟩
  have htilde_sum : ∑ i : Fin 4, tildeDeltaVec G G' i = δ := by
    simp [Fin.sum_univ_four, tildeDeltaVec_apply, G, G']
    by_cases h1 : δ = 0 <;> by_cases h2 : 1 - δ = 0 <;> simp [h1, h2]
  have hhat_sum : ∑ i : Fin 4, hatDeltaVec G G' i = δ := by
    simp [Fin.sum_univ_four, hatDeltaVec_apply, G, G']
    by_cases h1 : δ = 0 <;> by_cases h2 : 1 - δ = 0 <;> simp [h1, h2]
  have hdelta_eq : sparseDeltaParam G G' = δ := by
    rw [sparseDeltaParam_apply, htilde_sum, hhat_sum, max_self]
  have hG_le : ∀ i : Fin 4, G i ≤ Real.exp α * G' i + tildeDeltaVec G G' i := by
    have hA_ge : 1 ≤ Real.exp α := (Real.one_lt_exp_iff.mpr hα).le
    have hAδ : 0 ≤ Real.exp α * δ := mul_nonneg (Real.exp_pos α).le hδ0
    intro i; fin_cases i
    · simp [G, G', tildeDeltaVec_apply]
    · simp [G, G', tildeDeltaVec_apply]
    · by_cases h : δ = 0 <;> simp [G, G', tildeDeltaVec_apply, h, hAδ]
    · by_cases h : 1 - δ = 0
      · simp [G, G', tildeDeltaVec_apply, h]
      · simp only [Fin.reduceFinMk, Fin.isValue, G, G', Matrix.cons_val, tildeDeltaVec_apply, h,
          ↓reduceIte, add_zero]
        nlinarith
  have hG'_le : ∀ i : Fin 4, G' i ≤ Real.exp γ * G i + hatDeltaVec G G' i := by
    have hG_ge : 1 ≤ Real.exp γ := (Real.one_lt_exp_iff.mpr hγ).le
    have hGδ : 0 ≤ Real.exp γ * δ := mul_nonneg (Real.exp_pos γ).le hδ0
    intro i; fin_cases i
    · by_cases h : δ = 0 <;> simp [G, G', hatDeltaVec_apply, h, hGδ]
    · simp [G, G', hatDeltaVec_apply]
    · simp [G, G', hatDeltaVec_apply]
    · by_cases h : 1 - δ = 0
      · simp [G, G', hatDeltaVec_apply, h]
      · simp only [Fin.reduceFinMk, Fin.isValue, G, G', Matrix.cons_val, hatDeltaVec_apply, h,
          ↓reduceIte, add_zero]
        nlinarith
  have hupper := pairwiseCPL_le_alphaGammaDeltaCPL hG hG' hα hγ hδ0 hδ1 hε
    (fun i ↦ tildeDeltaVec_nonneg (hG.nonneg i)) (fun i ↦ hatDeltaVec_nonneg (hG'.nonneg i))
    htilde_sum.le hhat_sum.le hG_le hG'_le
  have hlower : alphaGammaDeltaCPL α γ δ ε ≤ pairwiseCPL G G' ε := by
    rw [hval, pairwiseCPL_apply]
    have hobj0 : cplObjective ({(0 : Fin 4)} : Finset (Fin 4)) G G' ε =
        1 + δ * (Real.exp ε - 1) := by
      rw [cplObjective_eq_linearFractional hG hG', Finset.sum_singleton, Finset.sum_singleton]
      simp only [G, G', Matrix.cons_val_zero]; ring
    rw [← hobj0]
    exact Real.log_le_log (cplObjective_pos hG hG' {(0 : Fin 4)} ε)
      (le_maxCplObjective {(0 : Fin 4)} G G' ε)
  exact ⟨G, G', hG, hG', fun i ↦ tildeDeltaVec_nonneg (hG.nonneg i),
    fun i ↦ hatDeltaVec_nonneg (hG'.nonneg i), htilde_sum, hhat_sum, hdelta_eq,
    hG_le, hG'_le, le_antisymm hupper hlower⟩

/-- Exact four-point attainability of `alphaGammaDeltaCPL`: for every $\alpha > 0$, $\gamma > 0$,
$\delta \in [0, 1]$, and $\varepsilon \ge 0$, there exist probability distributions
$G, G' : \mathrm{Fin}\, 4 \to \mathbb{R}$ whose canonical sparsity slack vectors
$\tilde{\delta} = \mathrm{tildeDeltaVec}(G, G')$ and $\hat{\delta} = \mathrm{hatDeltaVec}(G, G')$
each sum to $\delta$, satisfy the $(\alpha, \gamma, \delta)$ ratio-with-slack constraints, and
attain `pairwiseCPL G G' ε = alphaGammaDeltaCPL α γ δ ε`. -/
theorem exists_probDist_eq_alphaGammaDeltaCPL {α γ δ ε : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hε : 0 ≤ ε) :
    ∃ (G G' : Fin 4 → ℝ),
      IsProbDist G ∧ IsProbDist G' ∧
      (∀ i, 0 ≤ tildeDeltaVec G G' i) ∧
      (∀ i, 0 ≤ hatDeltaVec G G' i) ∧
      (∑ i : Fin 4, tildeDeltaVec G G' i = δ) ∧
      (∑ i : Fin 4, hatDeltaVec G G' i = δ) ∧
      sparseDeltaParam G G' = δ ∧
      (∀ i, G i ≤ Real.exp α * G' i + tildeDeltaVec G G' i) ∧
      (∀ i, G' i ≤ Real.exp γ * G i + hatDeltaVec G G' i) ∧
      pairwiseCPL G G' ε = alphaGammaDeltaCPL α γ δ ε := by
  by_cases hbr : Real.exp α - 1 - δ * (Real.exp ε - 1) < 0
  · exact exists_probDist_eq_alphaGammaDeltaCPL_branch1 hα hγ hδ0 hδ1 hε
      (alphaGammaDeltaCPL_of_lt hbr)
  · have hbr_ge : 0 ≤ Real.exp α - 1 - δ * (Real.exp ε - 1) := not_lt.mp hbr
    rcases hδ1.eq_or_lt with rfl | hδ_lt
    · have hval : alphaGammaDeltaCPL α γ 1 ε = Real.log (1 + 1 * (Real.exp ε - 1)) := by
        rw [alphaGammaDeltaCPL_eq_altRep hα hγ hbr_ge]
        have hopt0 : optGPrime α γ 1 = 0 := by simp [optGPrime_apply]
        rw [hopt0]; congr 1; ring
      exact exists_probDist_eq_alphaGammaDeltaCPL_branch1 hα hγ hδ0 le_rfl hε hval
    · set gStar : ℝ := optGPrime α γ δ
      have hA_gt : 0 < Real.exp α - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hα)
      have hG_gt : 0 < Real.exp γ - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hγ)
      have hD_pos : 0 < Real.exp (α + γ) - 1 :=
        sub_pos.mpr (Real.one_lt_exp_iff.mpr (add_pos hα hγ))
      have h1mδ : 0 < 1 - δ := sub_pos.mpr hδ_lt
      have hgStar_pos : 0 < gStar := by
        simp only [gStar, optGPrime_apply]; exact div_pos (mul_pos hG_gt h1mδ) hD_pos
      have hAgStar_pos : 0 < Real.exp α * gStar := mul_pos (Real.exp_pos α) hgStar_pos
      have hG3_eq : 1 - δ - Real.exp α * gStar =
          (1 - δ) * (Real.exp α - 1) / (Real.exp (α + γ) - 1) := by
        simp only [gStar, optGPrime_apply]; field_simp [hD_pos.ne']; rw [Real.exp_add]; ring
      have hG3_pos : 0 < 1 - δ - Real.exp α * gStar := by
        rw [hG3_eq]; exact div_pos (mul_pos h1mδ hA_gt) hD_pos
      have hG'3_eq : 1 - δ - gStar = Real.exp γ * (1 - δ - Real.exp α * gStar) := by
        rw [hG3_eq]; simp only [gStar, optGPrime_apply]
        field_simp [hD_pos.ne']; rw [Real.exp_add]; ring
      have hG'3_pos : 0 < 1 - δ - gStar := by rw [hG'3_eq]; exact mul_pos (Real.exp_pos γ) hG3_pos
      let G : Fin 4 → ℝ := ![δ, Real.exp α * gStar, 0, 1 - δ - Real.exp α * gStar]
      let G' : Fin 4 → ℝ := ![0, gStar, δ, 1 - δ - gStar]
      have hG : IsProbDist G := by
        rw [isProbDist_iff]
        refine ⟨fun i ↦ by fin_cases i <;> simp [G, hδ0, hAgStar_pos.le, hG3_pos.le], ?_⟩
        simp [Fin.sum_univ_four, G]
      have hG' : IsProbDist G' := by
        rw [isProbDist_iff]
        refine ⟨fun i ↦ by fin_cases i <;> simp [G', hδ0, hgStar_pos.le, hG'3_pos.le], ?_⟩
        simp [Fin.sum_univ_four, G']; ring
      have htilde_sum : ∑ i : Fin 4, tildeDeltaVec G G' i = δ := by
        simp [Fin.sum_univ_four, tildeDeltaVec_apply, G, G', hgStar_pos.ne', hG'3_pos.ne']
        by_cases h : δ = 0 <;> simp [h]
      have hhat_sum : ∑ i : Fin 4, hatDeltaVec G G' i = δ := by
        simp [Fin.sum_univ_four, hatDeltaVec_apply, G, G', hAgStar_pos.ne', hG3_pos.ne']
        by_cases h : δ = 0 <;> simp [h]
      have hdelta_eq : sparseDeltaParam G G' = δ := by
        rw [sparseDeltaParam_apply, htilde_sum, hhat_sum, max_self]
      have hAG_ge : 1 ≤ Real.exp α * Real.exp γ := by
        rw [← Real.exp_add]; exact (Real.one_lt_exp_iff.mpr (add_pos hα hγ)).le
      have hAδ : 0 ≤ Real.exp α * δ := mul_nonneg (Real.exp_pos α).le hδ0
      have hGδ : 0 ≤ Real.exp γ * δ := mul_nonneg (Real.exp_pos γ).le hδ0
      have hG_le : ∀ i : Fin 4, G i ≤ Real.exp α * G' i + tildeDeltaVec G G' i := by
        intro i; fin_cases i
        · simp [G, G', tildeDeltaVec_apply]
        · simp [G, G', tildeDeltaVec_apply, hgStar_pos.ne']
        · by_cases h : δ = 0 <;> simp [G, G', tildeDeltaVec_apply, h, hAδ]
        · simp only [Fin.reduceFinMk, Fin.isValue, G, G', Matrix.cons_val, tildeDeltaVec_apply,
            hG'3_pos.ne', ↓reduceIte, add_zero]
          rw [hG'3_eq]; nlinarith
      have hG'_le : ∀ i : Fin 4, G' i ≤ Real.exp γ * G i + hatDeltaVec G G' i := by
        intro i; fin_cases i
        · by_cases h : δ = 0 <;> simp [G, G', hatDeltaVec_apply, h, hGδ]
        · simp only [Fin.mk_one, Fin.isValue, G, G', Matrix.cons_val_one, Matrix.cons_val_zero,
            hatDeltaVec_apply, hAgStar_pos.ne', ↓reduceIte, add_zero]
          nlinarith
        · simp [G, G', hatDeltaVec_apply]
        · simp only [Fin.reduceFinMk, Fin.isValue, G, G', Matrix.cons_val, hatDeltaVec_apply,
            hG3_pos.ne', ↓reduceIte, add_zero]
          linarith [hG'3_eq]
      have hupper := pairwiseCPL_le_alphaGammaDeltaCPL hG hG' hα hγ hδ0 hδ1 hε
        (fun i ↦ tildeDeltaVec_nonneg (hG.nonneg i)) (fun i ↦ hatDeltaVec_nonneg (hG'.nonneg i))
        htilde_sum.le hhat_sum.le hG_le hG'_le
      have hlower : alphaGammaDeltaCPL α γ δ ε ≤ pairwiseCPL G G' ε := by
        rw [alphaGammaDeltaCPL_eq_altRep hα hγ hbr_ge, pairwiseCPL_apply]
        let S : Finset (Fin 4) := {(0 : Fin 4), (1 : Fin 4)}
        have hobj : cplObjective S G G' ε =
            (1 + (Real.exp α * gStar + δ) * (Real.exp ε - 1)) /
              (1 + gStar * (Real.exp ε - 1)) := by
          rw [cplObjective_eq_linearFractional hG hG']
          have hne : (0 : Fin 4) ≠ (1 : Fin 4) := by decide
          have hsumG : ∑ i ∈ S, G i = δ + Real.exp α * gStar := by
            simp [S, Finset.sum_pair hne, G]
          have hsumG' : ∑ i ∈ S, G' i = gStar := by simp [S, Finset.sum_pair hne, G']
          rw [hsumG, hsumG']; congr 1 <;> ring
        rw [← hobj]
        exact Real.log_le_log (cplObjective_pos hG hG' S ε) (le_maxCplObjective S G G' ε)
      exact ⟨G, G', hG, hG', fun i ↦ tildeDeltaVec_nonneg (hG.nonneg i),
        fun i ↦ hatDeltaVec_nonneg (hG'.nonneg i), htilde_sum, hhat_sum, hdelta_eq,
        hG_le, hG'_le, le_antisymm hupper hlower⟩

end SparseAlphaGammaDeltaTheorem

/-! ### Greedy Threshold Subset Optimality -/

section GreedyThresholdOptimality

variable {XHat : Type*}

/-- Optimal threshold subset $S^\star = \{i \in \hat{\mathcal{X}} : L^\star G'_i \le G_i\}$,
where $L^\star = \mathrm{maxCplObjective}(G, G', \varepsilon)$. For indices with $G'_i > 0$
this is precisely the likelihood-ratio threshold $G_i / G'_i \ge L^\star$, while indices with
$G'_i = 0$ and $G_i \ge 0$ are always included. -/
@[expose]
noncomputable def thresholdSubset [Fintype XHat] (G G' : XHat → ℝ) (ε : ℝ) : Finset XHat := by
  classical
  exact Finset.univ.filter fun i ↦ maxCplObjective G G' ε * G' i ≤ G i

/-- Unfolding formula for `thresholdSubset`. -/
lemma thresholdSubset_def [Fintype XHat] (G G' : XHat → ℝ) (ε : ℝ) :
    thresholdSubset G G' ε =
      @Finset.filter XHat (fun i ↦ maxCplObjective G G' ε * G' i ≤ G i)
        (Classical.decPred _) Finset.univ := rfl

/-- Membership characterization for `thresholdSubset`. -/
@[simp, grind =]
lemma mem_thresholdSubset_iff [Fintype XHat] {G G' : XHat → ℝ} {ε : ℝ} {i : XHat} :
    i ∈ thresholdSubset G G' ε ↔ maxCplObjective G G' ε * G' i ≤ G i := by
  classical
  simp [thresholdSubset]

/-- Ratio form of `thresholdSubset` membership when $G'_i > 0$:
$i \in S^\star \iff G_i / G'_i \ge \mathrm{maxCplObjective}(G, G', \varepsilon)$. -/
lemma mem_thresholdSubset_iff_div_ge [Fintype XHat] {G G' : XHat → ℝ} {ε : ℝ} {i : XHat}
    (hG'_pos : 0 < G' i) :
    i ∈ thresholdSubset G G' ε ↔ maxCplObjective G G' ε ≤ G i / G' i := by
  rw [mem_thresholdSubset_iff, le_div_iff₀ hG'_pos]

/-- Every index $i$ with $G'_i = 0$ and $G_i \ge 0$ belongs to `thresholdSubset G G' ε`. -/
lemma mem_thresholdSubset_of_eq_zero [Fintype XHat] {G G' : XHat → ℝ} {ε : ℝ} {i : XHat}
    (hGi : 0 ≤ G i) (hG'i : G' i = 0) :
    i ∈ thresholdSubset G G' ε := by
  rw [mem_thresholdSubset_iff, hG'i, mul_zero]; exact hGi

/-- Greedy insertion monotonicity: inserting an element $i \notin T$ whose ratio satisfies
`cplObjective T G G' ε * G' i ≤ G i` never decreases `cplObjective`. -/
theorem cplObjective_le_insert_of_threshold [Fintype XHat] [DecidableEq XHat]
    {G G' : XHat → ℝ} {ε : ℝ} (hG : IsProbDist G) (hG' : IsProbDist G') (hε : 0 ≤ ε)
    {T : Finset XHat} {i : XHat} (hi : i ∉ T)
    (hthresh : cplObjective T G G' ε * G' i ≤ G i) :
    cplObjective T G G' ε ≤ cplObjective (insert i T) G G' ε := by
  set c : ℝ := cplObjective T G G' ε
  have hdenT := one_add_exp_sub_one_mul_sum_pos hG' T ε
  have hdenI := one_add_exp_sub_one_mul_sum_pos hG' (insert i T) ε
  have hceq : 1 + (Real.exp ε - 1) * ∑ j ∈ T, G j =
      c * (1 + (Real.exp ε - 1) * ∑ j ∈ T, G' j) :=
    (div_eq_iff hdenT.ne').mp (cplObjective_eq_linearFractional hG hG' T ε).symm
  rw [cplObjective_eq_linearFractional hG hG' (insert i T) ε, le_div_iff₀ hdenI,
    Finset.sum_insert hi, Finset.sum_insert hi]
  linarith [mul_le_mul_of_nonneg_left hthresh (sub_nonneg.mpr (Real.one_le_exp hε))]

/-- Optimality of `thresholdSubset`: for probability distributions $G, G'$ and $\varepsilon > 0$,
`thresholdSubset G G' ε` attains the exact maximum `maxCplObjective G G' ε`. -/
theorem cplObjective_thresholdSubset_eq_maxCplObjective [Fintype XHat]
    {G G' : XHat → ℝ} {ε : ℝ} (hG : IsProbDist G) (hG' : IsProbDist G') (hε : 0 < ε) :
    cplObjective (thresholdSubset G G' ε) G G' ε = maxCplObjective G G' ε := by
  classical
  set L : ℝ := maxCplObjective G G' ε
  set S : Finset XHat := thresholdSubset G G' ε
  have hexp_pos : 0 < Real.exp ε - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
  have hlin_le : ∀ T : Finset XHat,
      (Real.exp ε - 1) * ∑ i ∈ T, (G i - L * G' i) ≤ L - 1 := by
    intro T
    have hle := le_maxCplObjective T G G' ε
    rw [cplObjective_eq_linearFractional hG hG' T ε,
      div_le_iff₀ (one_add_exp_sub_one_mul_sum_pos hG' T ε)] at hle
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; linarith
  obtain ⟨Tstar, _, hTstar⟩ :=
    Finset.exists_mem_eq_sup' (s := (Finset.univ : Finset (Finset XHat))) Finset.univ_nonempty
      (fun T ↦ cplObjective T G G' ε)
  have hlin_star : (Real.exp ε - 1) * ∑ i ∈ Tstar, (G i - L * G' i) = L - 1 := by
    have heq : L = cplObjective Tstar G G' ε := hTstar
    rw [cplObjective_eq_linearFractional hG hG' Tstar ε] at heq
    have hmul := (div_eq_iff (one_add_exp_sub_one_mul_sum_pos hG' Tstar ε).ne').mp heq.symm
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; linarith
  have hsum_le_S : ∑ i ∈ Tstar, (G i - L * G' i) ≤ ∑ i ∈ S, (G i - L * G' i) := by
    calc
      ∑ i ∈ Tstar, (G i - L * G' i) ≤ ∑ i ∈ Tstar, max 0 (G i - L * G' i) :=
        Finset.sum_le_sum fun i _ ↦ le_max_right _ _
      _ ≤ ∑ i : XHat, max 0 (G i - L * G' i) :=
        Finset.sum_le_univ_sum_of_nonneg fun i ↦ le_max_left _ _
      _ = (∑ i ∈ Finset.univ \ S, max 0 (G i - L * G' i)) +
          ∑ i ∈ S, max 0 (G i - L * G' i) :=
        (Finset.sum_sdiff (Finset.subset_univ S)).symm
      _ = 0 + ∑ i ∈ S, (G i - L * G' i) := by
        congr 1
        · refine Finset.sum_eq_zero fun i hi ↦ ?_
          have hlt : G i < L * G' i :=
            not_le.mp (mt mem_thresholdSubset_iff.mpr (Finset.mem_sdiff.mp hi).2)
          exact max_eq_left (sub_nonpos.mpr hlt.le)
        · refine Finset.sum_congr rfl fun i hi ↦ ?_
          exact max_eq_right (sub_nonneg.mpr (mem_thresholdSubset_iff.mp hi))
      _ = ∑ i ∈ S, (G i - L * G' i) := zero_add _
  have hS_eq : (Real.exp ε - 1) * ∑ i ∈ S, (G i - L * G' i) = L - 1 :=
    le_antisymm (hlin_le S) (hlin_star ▸ mul_le_mul_of_nonneg_left hsum_le_S hexp_pos.le)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hS_eq
  rw [cplObjective_eq_linearFractional hG hG' S ε,
    div_eq_iff (one_add_exp_sub_one_mul_sum_pos hG' S ε).ne']
  linarith

/-- Existential threshold optimality theorem: for any probability distributions $G, G'$ and
$\varepsilon > 0$, the threshold subset $S = \{i \in \hat{\mathcal{X}} : L^\star G'_i \le G_i\}$
attains `cplObjective S G G' ε = maxCplObjective G G' ε`. -/
theorem exists_threshold_subset_eq_maxCplObjective [Fintype XHat]
    {G G' : XHat → ℝ} {ε : ℝ} (hG : IsProbDist G) (hG' : IsProbDist G') (hε : 0 < ε) :
    ∃ S : Finset XHat,
      (∀ i : XHat, i ∈ S ↔ maxCplObjective G G' ε * G' i ≤ G i) ∧
      cplObjective S G G' ε = maxCplObjective G G' ε :=
  ⟨thresholdSubset G G' ε, fun _ ↦ mem_thresholdSubset_iff,
    cplObjective_thresholdSubset_eq_maxCplObjective hG hG' hε⟩

/-- Concrete non-degenerate sparse witness on `Fin 4`: the sparse probability distributions
$G = (\frac{1}{4}, \frac{1}{2}, 0, \frac{1}{4})$ and
$G' = (0, \frac{1}{4}, \frac{1}{4}, \frac{1}{2})$ jointly satisfy all hypotheses of
`pairwiseCPL_le_sparse_alphaGammaDeltaCPL` and `exists_threshold_subset_eq_maxCplObjective`
with $\alpha = \gamma = \ln 2 > 0$, $\delta = \frac{1}{4} \in (0, 1)$, and
$\varepsilon = \ln 2 > 0$. -/
theorem exists_nondegenerate_sparse_cpl_witness :
    ∃ (G G' : Fin 4 → ℝ) (ε : ℝ),
      0 < ε ∧ IsProbDist G ∧ IsProbDist G' ∧
      (∃ j : Fin 4, 0 < G j ∧ 0 < G' j) ∧
      sparseAlphaParam G G' = Real.log 2 ∧
      sparseGammaParam G G' = Real.log 2 ∧
      sparseDeltaParam G G' = 1 / 4 ∧
      pairwiseCPL G G' ε ≤
        alphaGammaDeltaCPL (sparseAlphaParam G G') (sparseGammaParam G G')
          (sparseDeltaParam G G') ε ∧
      cplObjective (thresholdSubset G G' ε) G G' ε = maxCplObjective G G' ε := by
  let G : Fin 4 → ℝ := ![1 / 4, 1 / 2, 0, 1 / 4]
  let G' : Fin 4 → ℝ := ![0, 1 / 4, 1 / 4, 1 / 2]
  have hG : IsProbDist G := by
    rw [isProbDist_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [G], by simp [Fin.sum_univ_four, G]; norm_num⟩
  have hG' : IsProbDist G' := by
    rw [isProbDist_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [G'], by simp [Fin.sum_univ_four, G']; norm_num⟩
  have hpos : ∃ j : Fin 4, 0 < G j ∧ 0 < G' j := ⟨1, by norm_num [G, G']⟩
  have hsupG : (Finset.univ : Finset (Fin 4)).sup' Finset.univ_nonempty
      (fun i ↦ G i / G' i) = 2 := by
    apply le_antisymm
    · exact Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ by fin_cases i <;> norm_num [G, G']
    · have h1 : G 1 / G' 1 = 2 := by norm_num [G, G']
      rw [← h1]; exact Finset.le_sup' (f := fun i : Fin 4 ↦ G i / G' i) (Finset.mem_univ 1)
  have hsupG' : (Finset.univ : Finset (Fin 4)).sup' Finset.univ_nonempty
      (fun i ↦ G' i / G i) = 2 := by
    apply le_antisymm
    · exact Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ by fin_cases i <;> norm_num [G, G']
    · have h3 : G' 3 / G 3 = 2 := by norm_num [G, G']
      rw [← h3]; exact Finset.le_sup' (f := fun i : Fin 4 ↦ G' i / G i) (Finset.mem_univ 3)
  have hα : sparseAlphaParam G G' = Real.log 2 := by rw [sparseAlphaParam_apply, hsupG]
  have hγ : sparseGammaParam G G' = Real.log 2 := by rw [sparseGammaParam_apply, hsupG']
  have hδ : sparseDeltaParam G G' = 1 / 4 := by
    rw [sparseDeltaParam_apply]
    have ht : ∑ i : Fin 4, tildeDeltaVec G G' i = 1 / 4 := by
      simp [Fin.sum_univ_four, tildeDeltaVec_apply, G, G']
    have hh : ∑ i : Fin 4, hatDeltaVec G G' i = 1 / 4 := by
      simp [Fin.sum_univ_four, hatDeltaVec_apply, G, G']
    rw [ht, hh, max_self]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact ⟨G, G', Real.log 2, hlog2, hG, hG', hpos, hα, hγ, hδ,
    pairwiseCPL_le_sparse_alphaGammaDeltaCPL hG hG' hpos (hα ▸ hlog2) (hγ ▸ hlog2) hlog2.le,
    cplObjective_thresholdSubset_eq_maxCplObjective hG hG' hlog2⟩

end GreedyThresholdOptimality

end Papers.arxiv_2608_03737
