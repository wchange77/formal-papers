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

public import Papers.arxiv_2608_03737.DistributionalUncertainty
import Mathlib.Data.Fin.VecNotation

/-!
# McCormick LP Relaxation, Uncertainty Estimators, Budget Calibration, and Counterexamples

This module formalizes the algorithmic and statistical components from Section 5.2, Section 5.4,
Appendix J, and Appendix K of Sandaru Jayawardana, Sennur Ulukus, Ming Ding, and Kanchana
Thilakarathna, *Dependency Triad: A Metric to Quantify the Dependencies Between Attributes for Local
Differential Privacy* (`arXiv:2608.03737v1`), together with compiling counterexamples documenting
the source discrepancies in `README.md#formalization-notes`:

1. **McCormick LP relaxation and Algorithm 1 soundness (Section 5.2 & Appendix J)**: upper and
   lower box gap parameters `mccormickMPlus` and `mccormickMMinus`, affine envelope
   `mccormickEnvelope`, feasibility predicate `IsMcCormickFeasible`, pointwise upper-envelope
   inequality `max_zero_sub_le_mccormickEnvelope`, relaxation dominance
   `uncertaintyPairPhi_le_of_mccormick_ub`, and end-to-end Algorithm 1 privacy guarantee
   `optimalCPL_le_algorithm1_dependencyTriadCPL`.
2. **Distributional uncertainty estimators (Section 5.4)**: naive relative uncertainty
   `naiveUncertainty`, multi-source range uncertainty `rangeUncertainty` (with exact containment
   theorems `isMatrixWithinUncertainty_rangeUncertainty` and
   `isMatrixWithinUncertainty_mean_rangeUncertainty`), empirical mean distribution
   `meanDistribution`, and sample standard-deviation uncertainty `stdUncertainty`.
3. **Privacy budget calibration (Appendix K)**: quadratic calibration loss `calibrationLoss`,
   feasibility predicate `IsCalibrationFeasible`, and uniform-splitting feasibility
   `splBudget_isCalibrationFeasible`.
4. **Compiling counterexamples for `README.md#formalization-notes`**:
   - `counterexample_thm48_missing_log`: discrepancy between the un-logged raw ratio in
     Theorem 4.8 / Definition 5.1 / Appendix J and Algorithm 1 line 12 at $\Delta = 0$.
   - `counterexample_thm48_unclamped_delta_neg_log_arg`: genuine positive stochastic matrices where
     unclamped $\hat{\delta}_{\mathrm{raw}} > 1$ makes the logarithm argument of $\hat{\beta}$
     strictly negative.
   - `counterexample_thm48_clamped_delta_one_singular`: genuine positive stochastic matrices where
     clamped $\hat{\delta} = 1$ with $\hat{\phi} < 1$ produces $\hat{\beta} = -\hat{\alpha}$ and a
     $0/0$ singularity in the second branch of Equation (14) / Algorithm 2.
   - `counterexample_mccormick_lp_neg_log_arg`: genuine positive stochastic matrices with
     $\hat{\delta}_{\mathrm{raw}} < 1$ where the McCormick LP relaxation produces a feasible value
     $\overline{\phi}_{\mathrm{LP}} > 1$ whose $\hat{\beta}$ logarithm argument is strictly
     negative.
   - `counterexample_corJ1_neg_beta`: two genuine positive stochastic matrices with distinct rows
     and $\hat{\delta}_{\mathrm{raw}} < 1$ whose Definition 5.1 Dependency Budgets have
     $\hat{\beta}_2 < \hat{\beta}_1 < 0$ and violate Corollary J.1's componentwise-maximum upper
     bound at $\varepsilon = \ln 3$.

## Main declarations

- `Papers.arxiv_2608_03737.mccormickMPlus`,
  `Papers.arxiv_2608_03737.mccormickMMinus`,
  `Papers.arxiv_2608_03737.mccormickEnvelope`,
  `Papers.arxiv_2608_03737.IsMcCormickFeasible`,
  `Papers.arxiv_2608_03737.max_zero_sub_le_mccormickEnvelope`,
  `Papers.arxiv_2608_03737.exists_mccormickFeasible_ge_sum_sub`,
  `Papers.arxiv_2608_03737.uncertaintyPairPhi_le_of_mccormick_ub`,
  `Papers.arxiv_2608_03737.optimalCPL_le_algorithm1_dependencyTriadCPL`,
  `Papers.arxiv_2608_03737.exists_nondegenerate_algorithm1_witness`: McCormick LP relaxation
  and Algorithm 1 soundness.
- `Papers.arxiv_2608_03737.naiveUncertainty`,
  `Papers.arxiv_2608_03737.rangeUncertainty`,
  `Papers.arxiv_2608_03737.meanDistribution`,
  `Papers.arxiv_2608_03737.stdUncertainty`,
  `Papers.arxiv_2608_03737.isMatrixWithinUncertainty_rangeUncertainty`,
  `Papers.arxiv_2608_03737.isDiscreteMarkovKernel_meanDistribution`,
  `Papers.arxiv_2608_03737.isMatrixWithinUncertainty_mean_rangeUncertainty`: Section 5.4
  uncertainty models.
- `Papers.arxiv_2608_03737.calibrationLoss`,
  `Papers.arxiv_2608_03737.IsCalibrationFeasible`,
  `Papers.arxiv_2608_03737.splBudget_isCalibrationFeasible`: Appendix K privacy budget
  calibration.
- `Papers.arxiv_2608_03737.counterexample_thm48_missing_log`,
  `Papers.arxiv_2608_03737.counterexample_thm48_unclamped_delta_neg_log_arg`,
  `Papers.arxiv_2608_03737.counterexample_thm48_clamped_delta_one_singular`,
  `Papers.arxiv_2608_03737.counterexample_mccormick_lp_neg_log_arg`,
  `Papers.arxiv_2608_03737.counterexample_corJ1_neg_beta`: compiling counterexamples supporting
  `README.md#formalization-notes`.

## Source correspondence

From `arXiv:2608.03737`:

- Section 5.2 (`paper/5-dependency_budget.tex:47-59`), Algorithm 1
  (`paper/algo_alpha_beta_delta.tex:1-54`), and
  Appendix J (`main.tex:681-695`):
  `mccormickMPlus`, `mccormickMMinus`, `mccormickEnvelope`, `IsMcCormickFeasible`,
  `max_zero_sub_le_mccormickEnvelope`, `exists_mccormickFeasible_ge_sum_sub`,
  `uncertaintyPairPhi_le_of_mccormick_ub`, `optimalCPL_le_algorithm1_dependencyTriadCPL`.
- Section 5.4 (`paper/5-dependency_budget.tex:67-101`):
  `naiveUncertainty`, `rangeUncertainty`, `meanDistribution`, `stdUncertainty`,
  `isMatrixWithinUncertainty_rangeUncertainty`, `isDiscreteMarkovKernel_meanDistribution`,
  `isMatrixWithinUncertainty_mean_rangeUncertainty`.
- Appendix K (`main.tex:707-727`): `calibrationLoss`,
  `IsCalibrationFeasible`, `splBudget_isCalibrationFeasible`.

## Formalization Notes

Documents and proves compiling counterexamples on strictly positive discrete Markov kernels for
the four discrepancies in `arXiv:2608.03737v1` (Theorem 4.8, Definition 5.1, Algorithm 1, and
Appendix J including Corollary J.1) recorded in `README.md#formalization-notes`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2608_03737

open InformationTheory ProbabilityTheory

/-! ### McCormick LP Relaxation and Algorithm 1 Soundness -/

section McCormickLP

variable {X_k XHat : Type*}

/-- Positive difference bound $M^+_i = \max(0, U_i - L'_i)$ in the McCormick LP relaxation. -/
@[expose]
def mccormickMPlus (U L' : XHat → ℝ) (i : XHat) : ℝ :=
  max 0 (U i - L' i)

/-- Unfolding formula for `mccormickMPlus`. -/
lemma mccormickMPlus_def (U L' : XHat → ℝ) :
    mccormickMPlus U L' = fun i ↦ max 0 (U i - L' i) := rfl

/-- Pointwise evaluation formula for `mccormickMPlus`. -/
@[simp, grind =]
lemma mccormickMPlus_apply (U L' : XHat → ℝ) (i : XHat) :
    mccormickMPlus U L' i = max 0 (U i - L' i) := rfl

/-- Negative difference bound $M^-_i = \max(0, U'_i - L_i)$ in the McCormick LP relaxation. -/
@[expose]
def mccormickMMinus (U' L : XHat → ℝ) (i : XHat) : ℝ :=
  max 0 (U' i - L i)

/-- Unfolding formula for `mccormickMMinus`. -/
lemma mccormickMMinus_def (U' L : XHat → ℝ) :
    mccormickMMinus U' L = fun i ↦ max 0 (U' i - L i) := rfl

/-- Pointwise evaluation formula for `mccormickMMinus`. -/
@[simp, grind =]
lemma mccormickMMinus_apply (U' L : XHat → ℝ) (i : XHat) :
    mccormickMMinus U' L i = max 0 (U' i - L i) := rfl

/-- Affine McCormick upper envelope
$\frac{M^+_i}{M^+_i + M^-_i} (G_i - G'_i + M^-_i)$ for $\max(0, G_i - G'_i)$ on the box
$G_i \in [L_i, U_i]$, $G'_i \in [L'_i, U'_i]$. When $M^+_i + M^-_i = 0$ the expression evaluates
to $0$. -/
@[expose]
noncomputable def mccormickEnvelope (L U L' U' G G' : XHat → ℝ) (i : XHat) : ℝ :=
  mccormickMPlus U L' i / (mccormickMPlus U L' i + mccormickMMinus U' L i) *
    (G i - G' i + mccormickMMinus U' L i)

/-- Unfolding formula for `mccormickEnvelope`. -/
lemma mccormickEnvelope_def (L U L' U' G G' : XHat → ℝ) :
    mccormickEnvelope L U L' U' G G' = fun i ↦
      mccormickMPlus U L' i / (mccormickMPlus U L' i + mccormickMMinus U' L i) *
        (G i - G' i + mccormickMMinus U' L i) := rfl

/-- Pointwise evaluation formula for `mccormickEnvelope`. -/
@[simp, grind =]
lemma mccormickEnvelope_apply (L U L' U' G G' : XHat → ℝ) (i : XHat) :
    mccormickEnvelope L U L' U' G G' i =
      mccormickMPlus U L' i / (mccormickMPlus U L' i + mccormickMMinus U' L i) *
        (G i - G' i + mccormickMMinus U' L i) := rfl

/-- Feasibility predicate for the McCormick LP relaxation of the worst-case subset mass gap:
$0 \le Z_i \le \mathrm{mccormickEnvelope}(L, U, L', U', G, G')_i$, $L \le G \le U$,
$\sum_i G_i = 1$, $L' \le G' \le U'$, and $\sum_i G'_i = 1$. -/
@[expose]
def IsMcCormickFeasible [Fintype XHat] (L U L' U' Z G G' : XHat → ℝ) : Prop :=
  (∀ i : XHat, 0 ≤ Z i ∧ Z i ≤ mccormickEnvelope L U L' U' G G' i) ∧
    (∀ i : XHat, L i ≤ G i ∧ G i ≤ U i) ∧ (∑ i : XHat, G i = 1) ∧
    (∀ i : XHat, L' i ≤ G' i ∧ G' i ≤ U' i) ∧ (∑ i : XHat, G' i = 1)

/-- Unfolding formula for `IsMcCormickFeasible`. -/
lemma isMcCormickFeasible_def [Fintype XHat] (L U L' U' Z G G' : XHat → ℝ) :
    IsMcCormickFeasible L U L' U' Z G G' =
      ((∀ i : XHat, 0 ≤ Z i ∧ Z i ≤ mccormickEnvelope L U L' U' G G' i) ∧
        (∀ i : XHat, L i ≤ G i ∧ G i ≤ U i) ∧ (∑ i : XHat, G i = 1) ∧
        (∀ i : XHat, L' i ≤ G' i ∧ G' i ≤ U' i) ∧ (∑ i : XHat, G' i = 1)) := rfl

/-- Characterization of `IsMcCormickFeasible`. -/
@[simp, grind =]
lemma isMcCormickFeasible_iff [Fintype XHat] {L U L' U' Z G G' : XHat → ℝ} :
    IsMcCormickFeasible L U L' U' Z G G' ↔
      (∀ i : XHat, 0 ≤ Z i ∧ Z i ≤ mccormickEnvelope L U L' U' G G' i) ∧
        (∀ i : XHat, L i ≤ G i ∧ G i ≤ U i) ∧ (∑ i : XHat, G i = 1) ∧
        (∀ i : XHat, L' i ≤ G' i ∧ G' i ≤ U' i) ∧ (∑ i : XHat, G' i = 1) := Iff.rfl

/-- Pointwise McCormick envelope inequality: whenever $L_i \le G_i \le U_i$ and
$L'_i \le G'_i \le U'_i$, the convex function $\max(0, G_i - G'_i)$ is bounded above by the
affine envelope `mccormickEnvelope L U L' U' G G' i`. -/
theorem max_zero_sub_le_mccormickEnvelope {L U L' U' G G' : XHat → ℝ} {i : XHat}
    (hG : L i ≤ G i ∧ G i ≤ U i) (hG' : L' i ≤ G' i ∧ G' i ≤ U' i) :
    max 0 (G i - G' i) ≤ mccormickEnvelope L U L' U' G G' i := by
  rw [mccormickEnvelope_apply]
  set mp : ℝ := mccormickMPlus U L' i
  set mm : ℝ := mccormickMMinus U' L i
  have hmp0 : 0 ≤ mp := le_max_left 0 _
  have hmm0 : 0 ≤ mm := le_max_left 0 _
  have hdiff_le : G i - G' i ≤ mp := le_trans (sub_le_sub hG.2 hG'.1) (le_max_right 0 _)
  have hneg_le : -(G i - G' i) ≤ mm := by
    have h1 : G' i - G i ≤ U' i - L i := sub_le_sub hG'.2 hG.1
    have h2 : U' i - L i ≤ mm := le_max_right 0 _
    linarith
  have hsum_nonneg : 0 ≤ mp + mm := add_nonneg hmp0 hmm0
  rcases hsum_nonneg.eq_or_lt with hsum0 | hsum_pos
  · have hmp_eq : mp = 0 := by linarith
    rw [← hsum0, div_zero, zero_mul]
    exact max_le le_rfl (by linarith)
  · refine max_le ?_ ?_
    · exact mul_nonneg (div_nonneg hmp0 hsum_pos.le) (by linarith)
    · rw [div_mul_eq_mul_div, le_div_iff₀ hsum_pos]
      have hid :
          mp * (G i - G' i + mm) - (G i - G' i) * (mp + mm) = mm * (mp - (G i - G' i)) := by ring
      have hprod : 0 ≤ mm * (mp - (G i - G' i)) := mul_nonneg hmm0 (sub_nonneg.mpr hdiff_le)
      linarith

/-- Any probability distributions $(G, G')$ inside the coordinate boxes $[L, U]$ and $[L', U']$
induce an LP-feasible point $(Z, G, G')$ whose objective $\sum_i Z_i$ upper-bounds
$\sum_{i \in S} G_i - \sum_{i \in S} G'_i$ for every subset $S \subseteq \hat{\mathcal{X}}$. -/
theorem exists_mccormickFeasible_ge_sum_sub [Fintype XHat] {L U L' U' G G' : XHat → ℝ}
    (hG_bd : ∀ i, L i ≤ G i ∧ G i ≤ U i) (hG_sum : ∑ i : XHat, G i = 1)
    (hG'_bd : ∀ i, L' i ≤ G' i ∧ G' i ≤ U' i) (hG'_sum : ∑ i : XHat, G' i = 1) :
    ∃ Z : XHat → ℝ, IsMcCormickFeasible L U L' U' Z G G' ∧
      ∀ S : Finset XHat, (∑ i ∈ S, G i) - (∑ i ∈ S, G' i) ≤ ∑ i : XHat, Z i := by
  let Z : XHat → ℝ := mccormickEnvelope L U L' U' G G'
  have hZ_ge : ∀ i : XHat, max 0 (G i - G' i) ≤ Z i := fun i ↦
    max_zero_sub_le_mccormickEnvelope (hG_bd i) (hG'_bd i)
  refine ⟨Z, ⟨fun i ↦ ⟨le_trans (le_max_left 0 _) (hZ_ge i), le_rfl⟩,
    hG_bd, hG_sum, hG'_bd, hG'_sum⟩, fun S ↦ ?_⟩
  rw [← Finset.sum_sub_distrib]
  calc
    ∑ i ∈ S, (G i - G' i) ≤ ∑ i ∈ S, max 0 (G i - G' i) :=
      Finset.sum_le_sum fun i _ ↦ le_max_right 0 _
    _ ≤ ∑ i : XHat, max 0 (G i - G' i) :=
      Finset.sum_le_univ_sum_of_nonneg fun i ↦ le_max_left 0 _
    _ ≤ ∑ i : XHat, Z i := Finset.sum_le_sum fun i _ ↦ hZ_ge i

/-- Any upper bound on the McCormick LP objective over the clamped or unclamped uncertainty box
upper-bounds the exact worst-case subset mass gap `uncertaintyPairPhi`. -/
theorem uncertaintyPairPhi_le_of_mccormick_ub [Fintype XHat]
    {G_K Δ G'_K Δ' L U L' U' : XHat → ℝ} {φ_lp : ℝ}
    (hG_K : IsProbDist G_K) (hG'_K : IsProbDist G'_K)
    (hΔ : ∀ i, 0 ≤ Δ i) (hΔ' : ∀ i, 0 ≤ Δ' i)
    (hL : ∀ i, L i ≤ boxLower G_K Δ i) (hU : ∀ i, boxUpper G_K Δ i ≤ U i)
    (hL' : ∀ i, L' i ≤ boxLower G'_K Δ' i) (hU' : ∀ i, boxUpper G'_K Δ' i ≤ U' i)
    (hub : ∀ Z G G' : XHat → ℝ, IsMcCormickFeasible L U L' U' Z G G' → ∑ i : XHat, Z i ≤ φ_lp) :
    uncertaintyPairPhi G_K Δ G'_K Δ' ≤ φ_lp := by
  obtain ⟨S, G, G', hG, hG', hboxG, hboxG', hatt⟩ :=
    exists_attaining_uncertaintyPairPhi hG_K hG'_K hΔ hΔ'
  have hG_bd : ∀ i, L i ≤ G i ∧ G i ≤ U i := fun i ↦
    ⟨le_trans (hL i) (mem_boxLower_boxUpper hG hboxG i).1,
      le_trans (mem_boxLower_boxUpper hG hboxG i).2 (hU i)⟩
  have hG'_bd : ∀ i, L' i ≤ G' i ∧ G' i ≤ U' i := fun i ↦
    ⟨le_trans (hL' i) (mem_boxLower_boxUpper hG' hboxG' i).1,
      le_trans (mem_boxLower_boxUpper hG' hboxG' i).2 (hU' i)⟩
  obtain ⟨Z, hfeas, hleZ⟩ :=
    exists_mccormickFeasible_ge_sum_sub hG_bd hG.sum_eq_one hG'_bd hG'.sum_eq_one
  rw [← hatt]
  exact le_trans (hleZ S) (hub Z G G' hfeas)

/-- End-to-end McCormick LP relaxation soundness bound: if $\varphi_{\mathrm{LP}}$ upper-bounds
the McCormick LP objective across every pair $(x, x') \in \mathcal{X}_k^2$ over the raw uncertainty
boxes $[P_K(\cdot \mid x) - \Delta_x,\, P_K(\cdot \mid x) + \Delta_x]$, $\hat{\alpha} > 0$,
$\hat{\delta}_{\mathrm{raw}} < 1$, and $\varphi_{\mathrm{LP}}$ satisfies the logarithm-domain
condition $1 + (-1 + \varphi_{\mathrm{LP}}) e^{\hat{\alpha}} - \hat{\delta} < 0$, then the
resulting Dependency Triad upper-bounds $\mathrm{CPL}^\star(P_A, \varepsilon)$ for all
$P_A$ within uncertainty $\Delta$ of $P_K$ and all $\varepsilon \ge 0$. -/
theorem optimalCPL_le_algorithm1_dependencyTriadCPL [Fintype X_k] [Nonempty X_k]
    [Fintype XHat] [Nonempty XHat] {P_A P_K Δ : X_k → XHat → ℝ} {φ_lp ε : ℝ}
    (hP_A : IsDiscreteMarkovKernel P_A) (hP_K : IsDiscreteMarkovKernel P_K)
    (hΔ : ∀ x u, 0 ≤ Δ x u) (hmat : IsMatrixWithinUncertainty P_A P_K Δ)
    (hα : 0 < uncertaintyAlpha P_K Δ) (hδ_lt : uncertaintyDeltaRaw P_K Δ < 1)
    (hlp : ∀ x x' : X_k, ∀ Z G G' : XHat → ℝ,
      IsMcCormickFeasible (fun u ↦ P_K x u - Δ x u) (fun u ↦ P_K x u + Δ x u)
        (fun u ↦ P_K x' u - Δ x' u) (fun u ↦ P_K x' u + Δ x' u) Z G G' →
      ∑ u : XHat, Z u ≤ φ_lp)
    (hden : 1 + (-1 + φ_lp) * Real.exp (uncertaintyAlpha P_K Δ) - uncertaintyDelta P_K Δ < 0)
    (hε : 0 ≤ ε) :
    optimalCPL P_A ε ≤
      dependencyTriadCPL (uncertaintyAlpha P_K Δ)
        (limitCalibratedBeta (uncertaintyAlpha P_K Δ) (uncertaintyDelta P_K Δ) φ_lp)
        (uncertaintyDelta P_K Δ) ε := by
  have hφ_ge : uncertaintyPhi P_K Δ ≤ φ_lp := by
    rw [uncertaintyPhi_apply]
    refine Finset.sup'_le Finset.univ_nonempty _ fun p _ ↦ ?_
    exact uncertaintyPairPhi_le_of_mccormick_ub (hP_K p.1) (hP_K p.2) (hΔ p.1) (hΔ p.2)
      (fun u ↦ le_max_right 0 _) (fun u ↦ min_le_right 1 _)
      (fun u ↦ le_max_right 0 _) (fun u ↦ min_le_right 1 _) (hlp p.1 p.2)
  exact optimalCPL_le_uncertainty_dependencyTriadCPL_of_ge_phi hP_A hP_K hΔ hmat hα hδ_lt
    hφ_ge hden hε

/-- Joint intended-domain non-vacuity witness for Algorithm 1
(`optimalCPL_le_algorithm1_dependencyTriadCPL`) on `Fin 2 → Fin 3 → ℝ`: for
$P_K = ((1/2, 1/4, 1/4), (1/12, 1/3, 7/12))$,
$P_A = ((11/24, 7/24, 1/4), (1/8, 1/3, 13/24)) \ne P_K$, positive uncertainty $\Delta \equiv 1/12$,
and McCormick LP upper bound $\varphi_{\mathrm{LP}} = 2/3$, all hypotheses of
`optimalCPL_le_algorithm1_dependencyTriadCPL` hold simultaneously with $\hat{\alpha} = \ln 4 > 0$,
$\hat{\delta}_{\mathrm{raw}} = 7/12 \in (0, 1)$, and
$1 + (-1 + \varphi_{\mathrm{LP}}) e^{\hat{\alpha}} - \hat{\delta} = -11/12 < 0$. -/
theorem exists_nondegenerate_algorithm1_witness :
    ∃ (P_A P_K Δ : Fin 2 → Fin 3 → ℝ) (φ_lp : ℝ),
      IsDiscreteMarkovKernel P_A ∧ IsDiscreteMarkovKernel P_K ∧
      P_A ≠ P_K ∧ (∀ x u, 0 < Δ x u) ∧
      IsMatrixWithinUncertainty P_A P_K Δ ∧
      0 < uncertaintyAlpha P_K Δ ∧
      0 < uncertaintyDeltaRaw P_K Δ ∧ uncertaintyDeltaRaw P_K Δ < 1 ∧
      (∀ x x' : Fin 2, ∀ Z G G' : Fin 3 → ℝ,
        IsMcCormickFeasible (fun u ↦ P_K x u - Δ x u) (fun u ↦ P_K x u + Δ x u)
          (fun u ↦ P_K x' u - Δ x' u) (fun u ↦ P_K x' u + Δ x' u) Z G G' →
        ∑ u : Fin 3, Z u ≤ φ_lp) ∧
      1 + (-1 + φ_lp) * Real.exp (uncertaintyAlpha P_K Δ) - uncertaintyDelta P_K Δ < 0 ∧
      ∀ ε, 0 ≤ ε →
        optimalCPL P_A ε ≤
          dependencyTriadCPL (uncertaintyAlpha P_K Δ)
            (limitCalibratedBeta (uncertaintyAlpha P_K Δ) (uncertaintyDelta P_K Δ) φ_lp)
            (uncertaintyDelta P_K Δ) ε := by
  let P_K : Fin 2 → Fin 3 → ℝ :=
    fun x ↦ if x = 0 then ![1 / 2, 1 / 4, 1 / 4] else ![1 / 12, 1 / 3, 7 / 12]
  let P_A : Fin 2 → Fin 3 → ℝ :=
    fun x ↦ if x = 0 then ![11 / 24, 7 / 24, 1 / 4] else ![1 / 8, 1 / 3, 13 / 24]
  let Δ : Fin 2 → Fin 3 → ℝ := fun _ _ ↦ 1 / 12
  let φ_lp : ℝ := 2 / 3
  have hP_A : IsDiscreteMarkovKernel P_A := by
    rw [isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
    refine ⟨fun x u ↦ by fin_cases x <;> fin_cases u <;> norm_num [P_A],
      fun x ↦ by fin_cases x <;> (simp [Fin.sum_univ_three, P_A]; norm_num)⟩
  have hP_K : IsDiscreteMarkovKernel P_K := by
    rw [isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
    refine ⟨fun x u ↦ by fin_cases x <;> fin_cases u <;> norm_num [P_K],
      fun x ↦ by fin_cases x <;> (simp [Fin.sum_univ_three, P_K]; norm_num)⟩
  have hne : P_A ≠ P_K := fun h ↦ by
    have h0 := congr_fun (congr_fun h 0) 0
    norm_num [P_A, P_K] at h0
  have hΔ_pos : ∀ x u, 0 < Δ x u := fun _ _ ↦ by norm_num [Δ]
  have hmat : IsMatrixWithinUncertainty P_A P_K Δ := by
    rw [isMatrixWithinUncertainty_iff]
    intro x u
    fin_cases x <;> fin_cases u <;> norm_num [P_A, P_K, Δ]
  have hpair_val : ∀ x x' : Fin 2,
      uncertaintyPairDelta P_K Δ x x' =
        if x' = 1 then (if x = 0 then 7 / 12 else 1 / 6) else 0 := by
    intro x x'
    classical
    rw [uncertaintyPairDelta_def, Finset.sum_filter, Fin.sum_univ_three]
    fin_cases x <;> fin_cases x' <;> norm_num [P_K, Δ]
  have hδ_pos : 0 < uncertaintyDeltaRaw P_K Δ := by
    have h01 : uncertaintyPairDelta P_K Δ 0 1 = 7 / 12 := by rw [hpair_val]; norm_num
    linarith [uncertaintyPairDelta_le_uncertaintyDeltaRaw P_K Δ 0 1]
  have hδ_raw : uncertaintyDeltaRaw P_K Δ = 7 / 12 := by
    apply le_antisymm
    · rw [uncertaintyDeltaRaw_apply]
      refine Finset.sup'_le Finset.univ_nonempty _ fun ⟨x, x'⟩ _ ↦ ?_
      rw [hpair_val x x']
      fin_cases x <;> fin_cases x' <;> norm_num
    · have h01 : uncertaintyPairDelta P_K Δ 0 1 = 7 / 12 := by rw [hpair_val]; norm_num
      linarith [uncertaintyPairDelta_le_uncertaintyDeltaRaw P_K Δ 0 1]
  have hδ_lt : uncertaintyDeltaRaw P_K Δ < 1 := by rw [hδ_raw]; norm_num
  have hδ : uncertaintyDelta P_K Δ = 7 / 12 := by
    rw [uncertaintyDelta_apply, hδ_raw]
    norm_num
  have hratio : uncertaintyAlphaRatio P_K Δ = 4 := by
    rw [uncertaintyAlphaRatio_apply]
    apply le_antisymm
    · refine Finset.sup'_le Finset.univ_nonempty _ fun ⟨x, x', u⟩ _ ↦ ?_
      by_cases hp : 0 < P_K x' u - Δ x' u
      · simp only [hp, ↓reduceIte]
        fin_cases x <;> fin_cases x' <;> fin_cases u <;>
          norm_num [P_K, Δ] at hp <;> norm_num [P_K, Δ]
      · simp only [hp, ↓reduceIte]; norm_num
    · let f : Fin 2 × Fin 2 × Fin 3 → ℝ := fun p ↦
        @ite _ (0 < P_K p.2.1 p.2.2 - Δ p.2.1 p.2.2) (Classical.dec _)
          (min 1 (P_K p.1 p.2.2 + Δ p.1 p.2.2) / (P_K p.2.1 p.2.2 - Δ p.2.1 p.2.2)) 0
      have hval : f (1, 0, 2) = 4 := by
        simp only [f]
        have hp : 0 < P_K 0 2 - Δ 0 2 := by norm_num [P_K, Δ]
        simp only [hp, ↓reduceIte]
        norm_num [P_K, Δ]
      have hmem := Finset.le_sup' (f := f) (Finset.mem_univ ((1 : Fin 2), (0 : Fin 2), (2 : Fin 3)))
      simpa only [f, hval] using hmem
  have hα_eq : uncertaintyAlpha P_K Δ = Real.log 4 := by rw [uncertaintyAlpha_apply, hratio]
  have hα : 0 < uncertaintyAlpha P_K Δ := by rw [hα_eq]; exact Real.log_pos (by norm_num)
  have hlp : ∀ x x' : Fin 2, ∀ Z G G' : Fin 3 → ℝ,
      IsMcCormickFeasible (fun u ↦ P_K x u - Δ x u) (fun u ↦ P_K x u + Δ x u)
        (fun u ↦ P_K x' u - Δ x' u) (fun u ↦ P_K x' u + Δ x' u) Z G G' →
      ∑ u : Fin 3, Z u ≤ φ_lp := by
    intro x x' Z G G' ⟨hZ, hG, hG_sum, hG', hG'_sum⟩
    have hZ0 := (hZ 0).2
    have hZ1 := (hZ 1).2
    have hZ2 := (hZ 2).2
    have hG0_lo := (hG 0).1; have hG0_hi := (hG 0).2
    have hG1_lo := (hG 1).1; have hG1_hi := (hG 1).2
    have hG2_lo := (hG 2).1; have hG2_hi := (hG 2).2
    have hG'0_lo := (hG' 0).1; have hG'0_hi := (hG' 0).2
    have hG'1_lo := (hG' 1).1; have hG'1_hi := (hG' 1).2
    have hG'2_lo := (hG' 2).1; have hG'2_hi := (hG' 2).2
    simp only [Fin.sum_univ_three] at hG_sum hG'_sum ⊢
    simp only [mccormickEnvelope_apply, mccormickMPlus_apply, mccormickMMinus_apply]
      at hZ0 hZ1 hZ2
    dsimp only [φ_lp]
    fin_cases x <;> fin_cases x' <;>
      ( norm_num [P_K, Δ] at hZ0 hZ1 hZ2 hG0_lo hG0_hi hG1_lo hG1_hi hG2_lo hG2_hi
        norm_num [P_K, Δ] at hG'0_lo hG'0_hi hG'1_lo hG'1_hi hG'2_lo hG'2_hi
        linarith )
  have hden : 1 + (-1 + φ_lp) * Real.exp (uncertaintyAlpha P_K Δ) - uncertaintyDelta P_K Δ < 0 := by
    rw [hα_eq, hδ, Real.exp_log (by norm_num)]
    norm_num [φ_lp]
  exact ⟨P_A, P_K, Δ, φ_lp, hP_A, hP_K, hne, hΔ_pos, hmat, hα, hδ_pos, hδ_lt, hlp, hden,
    fun ε hε ↦ optimalCPL_le_algorithm1_dependencyTriadCPL hP_A hP_K (fun x u ↦ (hΔ_pos x u).le)
      hmat hα hδ_lt hlp hden hε⟩

end McCormickLP

/-! ### Section 5.4: Distributional Uncertainty Constructions -/

section UncertaintyModels

variable {ι X_k XHat : Type*}

/-- Naive relative uncertainty $\Delta_{x, u} = e \cdot P_K(u \mid x)$ scaled by percentage error
$e \ge 0$. -/
@[expose]
def naiveUncertainty (e : ℝ) (P_K : X_k → XHat → ℝ) (x : X_k) (u : XHat) : ℝ :=
  e * P_K x u

/-- Unfolding formula for `naiveUncertainty`. -/
lemma naiveUncertainty_def (e : ℝ) (P_K : X_k → XHat → ℝ) :
    naiveUncertainty e P_K = fun x u ↦ e * P_K x u := rfl

/-- Pointwise evaluation formula for `naiveUncertainty`. -/
@[simp, grind =]
lemma naiveUncertainty_apply (e : ℝ) (P_K : X_k → XHat → ℝ) (x : X_k) (u : XHat) :
    naiveUncertainty e P_K x u = e * P_K x u := rfl

/-- Nonnegativity of `naiveUncertainty` when $e \ge 0$ and $P_K$ has nonnegative entries. -/
lemma naiveUncertainty_nonneg {e : ℝ} {P_K : X_k → XHat → ℝ}
    (he : 0 ≤ e) (hP_K : ∀ x u, 0 ≤ P_K x u) (x : X_k) (u : XHat) :
    0 ≤ naiveUncertainty e P_K x u :=
  mul_nonneg he (hP_K x u)

/-- Range-based distributional uncertainty
$\Delta_{x, u} = \max_{j} P_{K, j}(u \mid x) - \min_{j} P_{K, j}(u \mid x)$ across a nonempty
finite collection of observed conditional distributions. -/
@[expose]
noncomputable def rangeUncertainty [Fintype ι] [Nonempty ι]
    (samples : ι → X_k → XHat → ℝ) (x : X_k) (u : XHat) : ℝ :=
  (Finset.univ : Finset ι).sup' Finset.univ_nonempty (fun j ↦ samples j x u) -
    (Finset.univ : Finset ι).inf' Finset.univ_nonempty (fun j ↦ samples j x u)

/-- Unfolding formula for `rangeUncertainty`. -/
lemma rangeUncertainty_def [Fintype ι] [Nonempty ι] (samples : ι → X_k → XHat → ℝ) :
    rangeUncertainty samples = fun x u ↦
      (Finset.univ : Finset ι).sup' Finset.univ_nonempty (fun j ↦ samples j x u) -
        (Finset.univ : Finset ι).inf' Finset.univ_nonempty (fun j ↦ samples j x u) := rfl

/-- Pointwise evaluation formula for `rangeUncertainty`. -/
@[simp, grind =]
lemma rangeUncertainty_apply [Fintype ι] [Nonempty ι]
    (samples : ι → X_k → XHat → ℝ) (x : X_k) (u : XHat) :
    rangeUncertainty samples x u =
      (Finset.univ : Finset ι).sup' Finset.univ_nonempty (fun j ↦ samples j x u) -
        (Finset.univ : Finset ι).inf' Finset.univ_nonempty (fun j ↦ samples j x u) := rfl

/-- Nonnegativity of `rangeUncertainty`. -/
lemma rangeUncertainty_nonneg [Fintype ι] [Nonempty ι]
    (samples : ι → X_k → XHat → ℝ) (x : X_k) (u : XHat) :
    0 ≤ rangeUncertainty samples x u := by
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  rw [rangeUncertainty_apply, sub_nonneg]
  exact le_trans
    (Finset.inf'_le (f := fun j : ι ↦ samples j x u) (Finset.mem_univ j₀))
    (Finset.le_sup' (f := fun j : ι ↦ samples j x u) (Finset.mem_univ j₀))

/-- Any two distributions lying entrywise within the min-max range of `samples` (in particular, any
two observed distributions `samples j₁` and `samples j₂`) satisfy `IsMatrixWithinUncertainty` with
respect to `rangeUncertainty samples`. -/
theorem isMatrixWithinUncertainty_rangeUncertainty [Fintype ι] [Nonempty ι]
    (samples : ι → X_k → XHat → ℝ) (j₁ j₂ : ι) :
    IsMatrixWithinUncertainty (samples j₁) (samples j₂) (rangeUncertainty samples) := by
  rw [isMatrixWithinUncertainty_iff]
  intro x u
  rw [rangeUncertainty_apply, abs_sub_le_iff]
  have h1_le := Finset.le_sup' (f := fun j : ι ↦ samples j x u) (Finset.mem_univ j₁)
  have h2_le := Finset.le_sup' (f := fun j : ι ↦ samples j x u) (Finset.mem_univ j₂)
  have h1_ge := Finset.inf'_le (f := fun j : ι ↦ samples j x u) (Finset.mem_univ j₁)
  have h2_ge := Finset.inf'_le (f := fun j : ι ↦ samples j x u) (Finset.mem_univ j₂)
  constructor <;> linarith

/-- Entry-wise empirical mean distribution $\overline{P_K}(u \mid x) =
\frac{1}{N} \sum_{j=1}^N P_{K, j}(u \mid x)$ over $N$ known distributions. -/
@[expose]
noncomputable def meanDistribution [Fintype ι]
    (samples : ι → X_k → XHat → ℝ) (x : X_k) (u : XHat) : ℝ :=
  (∑ j : ι, samples j x u) / (Fintype.card ι : ℝ)

/-- Unfolding formula for `meanDistribution`. -/
lemma meanDistribution_def [Fintype ι] (samples : ι → X_k → XHat → ℝ) :
    meanDistribution samples = fun x u ↦
      (∑ j : ι, samples j x u) / (Fintype.card ι : ℝ) := rfl

/-- Pointwise evaluation formula for `meanDistribution`. -/
@[simp, grind =]
lemma meanDistribution_apply [Fintype ι] (samples : ι → X_k → XHat → ℝ) (x : X_k) (u : XHat) :
    meanDistribution samples x u = (∑ j : ι, samples j x u) / (Fintype.card ι : ℝ) := rfl

/-- The empirical mean of a nonempty finite family of discrete Markov kernels is itself a discrete
Markov kernel. -/
theorem isDiscreteMarkovKernel_meanDistribution [Fintype ι] [Nonempty ι] [Fintype XHat]
    {samples : ι → X_k → XHat → ℝ} (hs : ∀ j : ι, IsDiscreteMarkovKernel (samples j)) :
    IsDiscreteMarkovKernel (meanDistribution samples) := by
  have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
  refine ⟨fun x u ↦ div_nonneg (Finset.sum_nonneg fun j _ ↦ (hs j x).nonneg u) hcard.le,
    fun x ↦ ?_⟩
  simp only [meanDistribution_apply, ← Finset.sum_div]
  rw [Finset.sum_comm]
  have hsum : ∑ j : ι, ∑ u : XHat, samples j x u = (Fintype.card ι : ℝ) := by
    simp [fun j ↦ (hs j x).sum_eq_one]
  rw [hsum, div_self hcard.ne']

/-- Every observed distribution `samples j` lies within `rangeUncertainty samples` of the empirical
mean distribution `meanDistribution samples`. -/
theorem isMatrixWithinUncertainty_mean_rangeUncertainty [Fintype ι] [Nonempty ι]
    (samples : ι → X_k → XHat → ℝ) (j₀ : ι) :
    IsMatrixWithinUncertainty (samples j₀) (meanDistribution samples)
      (rangeUncertainty samples) := by
  have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [isMatrixWithinUncertainty_iff]
  intro x u
  rw [rangeUncertainty_apply, meanDistribution_apply, abs_sub_le_iff]
  let M : ℝ := (Finset.univ : Finset ι).sup' Finset.univ_nonempty (fun j ↦ samples j x u)
  let m : ℝ := (Finset.univ : Finset ι).inf' Finset.univ_nonempty (fun j ↦ samples j x u)
  have hmean_le : (∑ j : ι, samples j x u) / (Fintype.card ι : ℝ) ≤ M := by
    rw [div_le_iff₀ hcard]
    calc
      ∑ j : ι, samples j x u ≤ ∑ _j : ι, M :=
        Finset.sum_le_sum fun j _ ↦
          Finset.le_sup' (f := fun k : ι ↦ samples k x u) (Finset.mem_univ j)
      _ = M * (Fintype.card ι : ℝ) := by simp [mul_comm]
  have hmean_ge : m ≤ (∑ j : ι, samples j x u) / (Fintype.card ι : ℝ) := by
    rw [le_div_iff₀ hcard]
    calc
      m * (Fintype.card ι : ℝ) = ∑ _j : ι, m := by simp [mul_comm]
      _ ≤ ∑ j : ι, samples j x u :=
        Finset.sum_le_sum fun j _ ↦
          Finset.inf'_le (f := fun k : ι ↦ samples k x u) (Finset.mem_univ j)
  have hj_le : samples j₀ x u ≤ M :=
    Finset.le_sup' (f := fun k : ι ↦ samples k x u) (Finset.mem_univ j₀)
  have hj_ge : m ≤ samples j₀ x u :=
    Finset.inf'_le (f := fun k : ι ↦ samples k x u) (Finset.mem_univ j₀)
  constructor <;> linarith

/-- Sample standard-deviation distributional uncertainty
$\Delta_{x, u} = \sqrt{\frac{\sum_{j=1}^N (P_{K, j}(u \mid x) - \overline{P_K}(u \mid x))^2}
{N - 1}}$. -/
@[expose]
noncomputable def stdUncertainty [Fintype ι]
    (samples : ι → X_k → XHat → ℝ) (x : X_k) (u : XHat) : ℝ :=
  Real.sqrt
    ((∑ j : ι, (samples j x u - meanDistribution samples x u) ^ 2) /
      ((Fintype.card ι : ℝ) - 1))

/-- Unfolding formula for `stdUncertainty`. -/
lemma stdUncertainty_def [Fintype ι] (samples : ι → X_k → XHat → ℝ) :
    stdUncertainty samples = fun x u ↦
      Real.sqrt
        ((∑ j : ι, (samples j x u - meanDistribution samples x u) ^ 2) /
          ((Fintype.card ι : ℝ) - 1)) := rfl

/-- Pointwise evaluation formula for `stdUncertainty`. -/
@[simp, grind =]
lemma stdUncertainty_apply [Fintype ι] (samples : ι → X_k → XHat → ℝ) (x : X_k) (u : XHat) :
    stdUncertainty samples x u =
      Real.sqrt
        ((∑ j : ι, (samples j x u - meanDistribution samples x u) ^ 2) /
          ((Fintype.card ι : ℝ) - 1)) := rfl

/-- Nonnegativity of `stdUncertainty` when at least two sample distributions are present
($1 < |\iota|$ so the Bessel denominator $N - 1$ is positive). -/
lemma stdUncertainty_nonneg [Fintype ι] (_hcard : 1 < Fintype.card ι)
    (samples : ι → X_k → XHat → ℝ) (x : X_k) (u : XHat) :
    0 ≤ stdUncertainty samples x u :=
  Real.sqrt_nonneg _

/-- Constant observed distributions have zero sample standard-deviation uncertainty when at least
two sample distributions are present ($1 < |\iota|$). -/
lemma stdUncertainty_const [Fintype ι] (hcard : 1 < Fintype.card ι)
    (P_K : X_k → XHat → ℝ) (x : X_k) (u : XHat) :
    stdUncertainty (fun _ : ι ↦ P_K) x u = 0 := by
  have hcard_ne : (Fintype.card ι : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (lt_trans zero_lt_one hcard).ne'
  rw [stdUncertainty_apply]
  have hmean : meanDistribution (fun _ : ι ↦ P_K) x u = P_K x u := by
    rw [meanDistribution_apply]
    simp [mul_div_cancel_left₀ _ hcard_ne]
  rw [hmean]
  simp

end UncertaintyModels

/-! ### Appendix K: Privacy Budget Calibration -/

section PrivacyBudgetCalibration

/-- Quadratic privacy-budget calibration loss
$\mathrm{Loss}(\overline{\varepsilon}) =
\sum_{k \in [n]} (\overline{\varepsilon}_k +
\sum_{i \ne k} L_{X_i \to X_k}(\overline{\varepsilon}_i) - \tilde{\varepsilon})^2$. -/
@[expose]
def calibrationLoss {n : ℕ} (εTarget : ℝ) (eps : Fin n → ℝ)
    (L : Fin n → Fin n → ℝ → ℝ) : ℝ :=
  ∑ k : Fin n, (eps k + (∑ i ∈ Finset.univ.erase k, L i k (eps i)) - εTarget) ^ 2

/-- Unfolding formula for `calibrationLoss`. -/
lemma calibrationLoss_def {n : ℕ} (εTarget : ℝ) (eps : Fin n → ℝ)
    (L : Fin n → Fin n → ℝ → ℝ) :
    calibrationLoss εTarget eps L =
      ∑ k : Fin n, (eps k + (∑ i ∈ Finset.univ.erase k, L i k (eps i)) - εTarget) ^ 2 := rfl

/-- Pointwise evaluation formula for `calibrationLoss`. -/
@[simp, grind =]
lemma calibrationLoss_apply {n : ℕ} (εTarget : ℝ) (eps : Fin n → ℝ)
    (L : Fin n → Fin n → ℝ → ℝ) :
    calibrationLoss εTarget eps L =
      ∑ k : Fin n, (eps k + (∑ i ∈ Finset.univ.erase k, L i k (eps i)) - εTarget) ^ 2 := rfl

/-- Nonnegativity of `calibrationLoss`. -/
lemma calibrationLoss_nonneg {n : ℕ} (εTarget : ℝ) (eps : Fin n → ℝ)
    (L : Fin n → Fin n → ℝ → ℝ) :
    0 ≤ calibrationLoss εTarget eps L :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Feasibility constraints for the multi-attribute privacy-budget calibration problem:
each attribute $k$ satisfies total privacy leakage $\overline{\varepsilon}_k +
\sum_{i \ne k} L_{i \to k}(\overline{\varepsilon}_i) \le \tilde{\varepsilon}$ and improves upon
uniform budget splitting $\overline{\varepsilon}_k \ge \tilde{\varepsilon} / n$. -/
@[expose]
def IsCalibrationFeasible {n : ℕ} (εTarget : ℝ) (eps : Fin n → ℝ)
    (L : Fin n → Fin n → ℝ → ℝ) : Prop :=
  (∀ k : Fin n, eps k + (∑ i ∈ Finset.univ.erase k, L i k (eps i)) ≤ εTarget) ∧
    (∀ k : Fin n, εTarget / (n : ℝ) ≤ eps k)

/-- Unfolding formula for `IsCalibrationFeasible`. -/
lemma isCalibrationFeasible_def {n : ℕ} (εTarget : ℝ) (eps : Fin n → ℝ)
    (L : Fin n → Fin n → ℝ → ℝ) :
    IsCalibrationFeasible εTarget eps L =
      ((∀ k : Fin n, eps k + (∑ i ∈ Finset.univ.erase k, L i k (eps i)) ≤ εTarget) ∧
        (∀ k : Fin n, εTarget / (n : ℝ) ≤ eps k)) := rfl

/-- Characterization of `IsCalibrationFeasible`. -/
@[simp, grind =]
lemma isCalibrationFeasible_iff {n : ℕ} {εTarget : ℝ} {eps : Fin n → ℝ}
    {L : Fin n → Fin n → ℝ → ℝ} :
    IsCalibrationFeasible εTarget eps L ↔
      (∀ k : Fin n, eps k + (∑ i ∈ Finset.univ.erase k, L i k (eps i)) ≤ εTarget) ∧
        (∀ k : Fin n, εTarget / (n : ℝ) ≤ eps k) := Iff.rfl

/-- Feasibility of uniform budget splitting (SPL): for $n \ge 1$ attributes and target total
privacy leakage $\tilde{\varepsilon} \ge 0$, if every pairwise CPL function satisfies
$L_{i \to k}(\varepsilon) \le \varepsilon$ for $\varepsilon \ge 0$ (which holds for `optimalCPL`
by `optimalCPL_le_eps`), then $\overline{\varepsilon}_k = \tilde{\varepsilon} / n$ is always
feasible for the calibration problem. -/
theorem splBudget_isCalibrationFeasible {n : ℕ} (hn : 0 < n) {εTarget : ℝ} (hε : 0 ≤ εTarget)
    {L : Fin n → Fin n → ℝ → ℝ} (hL : ∀ i k e, 0 ≤ e → L i k e ≤ e) :
    IsCalibrationFeasible εTarget (fun _ : Fin n ↦ εTarget / (n : ℝ)) L := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hdiv0 : 0 ≤ εTarget / (n : ℝ) := div_nonneg hε hn_pos.le
  refine ⟨fun k ↦ ?_, fun _ ↦ le_rfl⟩
  have hsum_le :
      ∑ i ∈ Finset.univ.erase k, L i k (εTarget / (n : ℝ)) ≤
        ∑ _i ∈ Finset.univ.erase k, (εTarget / (n : ℝ)) :=
    Finset.sum_le_sum fun i _ ↦ hL i k (εTarget / (n : ℝ)) hdiv0
  have hcard_erase : ((Finset.univ.erase k).card : ℝ) = (n : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin,
      Nat.cast_sub (Nat.succ_le_of_lt hn), Nat.cast_one]
  have hsum_eval :
      ∑ _i ∈ Finset.univ.erase k, (εTarget / (n : ℝ)) = ((n : ℝ) - 1) * (εTarget / (n : ℝ)) := by
    rw [Finset.sum_const, nsmul_eq_mul, hcard_erase]
  have htot : εTarget / (n : ℝ) + ((n : ℝ) - 1) * (εTarget / (n : ℝ)) = εTarget := by
    field_simp [hn_pos.ne']
    ring
  linarith

end PrivacyBudgetCalibration

/-! ### Compiling Source-Discrepancy Counterexamples (`README.md#formalization-notes`) -/

section SourceDiscrepancyCounterexamples

private lemma uncertaintyDeltaRaw_eq_of_pair_fin2 {XHat : Type*} [Fintype XHat]
    {P_K Δ : Fin 2 → XHat → ℝ} {c : ℝ}
    (hle : ∀ x x' : Fin 2, uncertaintyPairDelta P_K Δ x x' ≤ c)
    (heq : uncertaintyPairDelta P_K Δ 0 1 = c) :
    uncertaintyDeltaRaw P_K Δ = c :=
  le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun p _ ↦ hle p.1 p.2)
    (heq ▸ uncertaintyPairDelta_le_uncertaintyDeltaRaw P_K Δ 0 1)

private lemma uncertaintyAlphaRatio_eq_of_bounds {X XHat : Type*} [Fintype X] [Nonempty X]
    [Fintype XHat] [Nonempty XHat] {P_K Δ : X → XHat → ℝ} {c : ℝ} (hc0 : 0 ≤ c)
    (hle : ∀ x x' u, 0 < P_K x' u - Δ x' u →
      min 1 (P_K x u + Δ x u) / (P_K x' u - Δ x' u) ≤ c)
    {x₀ x₀' : X} {u₀ : XHat} (hpos : 0 < P_K x₀' u₀ - Δ x₀' u₀)
    (heq : min 1 (P_K x₀ u₀ + Δ x₀ u₀) / (P_K x₀' u₀ - Δ x₀' u₀) = c) :
    uncertaintyAlphaRatio P_K Δ = c := by
  refine le_antisymm ?_ (heq ▸ ratio_le_uncertaintyAlphaRatio hpos)
  rw [uncertaintyAlphaRatio_apply]
  refine Finset.sup'_le Finset.univ_nonempty _ fun p _ ↦ ?_
  by_cases hp : 0 < P_K p.2.1 p.2.2 - Δ p.2.1 p.2.2
  · simp only [hp, ↓reduceIte]
    exact hle p.1 p.2.1 p.2.2 hp
  · simp only [hp, ↓reduceIte]
    exact hc0

/-- Counterexample separating the un-logged maximum ratio from its logarithm at zero uncertainty:
on the strictly positive discrete Markov kernel $P_K = ((3/4, 1/4), (1/4, 3/4))$ with $\Delta = 0$,
`uncertaintyAlphaRatio P_K 0` evaluates to $3$, strictly exceeding the logarithmic parameter
`uncertaintyAlpha P_K 0 = ln 3`. -/
theorem counterexample_thm48_missing_log :
    ∃ (P_K : Fin 2 → Fin 2 → ℝ),
      IsDiscreteMarkovKernel P_K ∧ (∀ x u, 0 < P_K x u) ∧
      uncertaintyAlphaRatio P_K (fun _ _ ↦ 0) = 3 ∧
      uncertaintyAlpha P_K (fun _ _ ↦ 0) = Real.log 3 ∧
      uncertaintyAlphaRatio P_K (fun _ _ ↦ 0) ≠ uncertaintyAlpha P_K (fun _ _ ↦ 0) := by
  let P_K : Fin 2 → Fin 2 → ℝ :=
    fun x ↦ if x = 0 then ![3 / 4, 1 / 4] else ![1 / 4, 3 / 4]
  have hP_K : IsDiscreteMarkovKernel P_K := by
    rw [isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
    refine ⟨fun x u ↦ by fin_cases x <;> fin_cases u <;> norm_num [P_K],
      fun x ↦ by fin_cases x <;> (simp [Fin.sum_univ_two, P_K]; norm_num)⟩
  have hpos : ∀ x u, 0 < P_K x u := fun x u ↦ by fin_cases x <;> fin_cases u <;> norm_num [P_K]
  have hratio : uncertaintyAlphaRatio P_K (fun _ _ ↦ 0) = 3 :=
    uncertaintyAlphaRatio_eq_of_bounds (by norm_num)
      (fun x x' u hp ↦ by fin_cases x <;> fin_cases x' <;> fin_cases u <;> norm_num [P_K] at hp ⊢)
      (x₀ := (0 : Fin 2)) (x₀' := (1 : Fin 2)) (u₀ := (0 : Fin 2))
      (by norm_num [P_K]) (by norm_num [P_K])
  have halpha : uncertaintyAlpha P_K (fun _ _ ↦ 0) = Real.log 3 := by
    rw [uncertaintyAlpha_apply, hratio]
  have hne : uncertaintyAlphaRatio P_K (fun _ _ ↦ 0) ≠ uncertaintyAlpha P_K (fun _ _ ↦ 0) := by
    rw [hratio, halpha]
    have hlt : Real.log 3 < 3 := by
      have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
      linarith
    exact hlt.ne'
  exact ⟨P_K, hP_K, hpos, hratio, halpha, hne⟩

/-- Counterexample showing that unclamped $\hat{\delta}_{\mathrm{raw}} > 1$ drives the rational
argument of $\ln$ in $\hat{\beta}$ strictly negative: for strictly positive Markov kernels
$P_K = ((7/10, 3/10), (3/10, 7/10))$ and $P_A = ((4/5, 1/5), (1/5, 4/5))$ with
$\Delta \equiv 2/5 \ge |P_A - P_K|$, we have `uncertaintyDeltaRaw P_K Δ = 11/10 > 1`,
`uncertaintyPhi P_K Δ = 1`, and `uncertaintyAlpha P_K Δ = ln(10/3)`, for which the rational
argument equals $-4/3 < 0$ (and is likewise strictly negative for `uncertaintyAlphaRatio`). -/
theorem counterexample_thm48_unclamped_delta_neg_log_arg :
    ∃ (P_A P_K Δ : Fin 2 → Fin 2 → ℝ),
      IsDiscreteMarkovKernel P_A ∧ IsDiscreteMarkovKernel P_K ∧
      (∀ x u, 0 < P_A x u) ∧ (∀ x u, 0 < P_K x u) ∧
      IsMatrixWithinUncertainty P_A P_K Δ ∧
      uncertaintyDeltaRaw P_K Δ = 11 / 10 ∧
      uncertaintyPhi P_K Δ = 1 ∧
      uncertaintyAlpha P_K Δ = Real.log (10 / 3) ∧
      (1 + uncertaintyPhi P_K Δ +
          Real.exp (uncertaintyAlpha P_K Δ) * (-1 + uncertaintyDeltaRaw P_K Δ) -
          2 * uncertaintyDeltaRaw P_K Δ) /
        (1 + (-1 + uncertaintyPhi P_K Δ) * Real.exp (uncertaintyAlpha P_K Δ) -
          uncertaintyDeltaRaw P_K Δ) = -4 / 3 ∧
      (1 + uncertaintyPhi P_K Δ +
          Real.exp (uncertaintyAlphaRatio P_K Δ) * (-1 + uncertaintyDeltaRaw P_K Δ) -
          2 * uncertaintyDeltaRaw P_K Δ) /
        (1 + (-1 + uncertaintyPhi P_K Δ) * Real.exp (uncertaintyAlphaRatio P_K Δ) -
          uncertaintyDeltaRaw P_K Δ) < 0 := by
  let P_K : Fin 2 → Fin 2 → ℝ :=
    fun x ↦ if x = 0 then ![7 / 10, 3 / 10] else ![3 / 10, 7 / 10]
  let P_A : Fin 2 → Fin 2 → ℝ :=
    fun x ↦ if x = 0 then ![4 / 5, 1 / 5] else ![1 / 5, 4 / 5]
  let Δ : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 2 / 5
  have hP_A : IsDiscreteMarkovKernel P_A := by
    rw [isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
    refine ⟨fun x u ↦ by fin_cases x <;> fin_cases u <;> norm_num [P_A],
      fun x ↦ by fin_cases x <;> (simp [Fin.sum_univ_two, P_A]; norm_num)⟩
  have hP_K : IsDiscreteMarkovKernel P_K := by
    rw [isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
    refine ⟨fun x u ↦ by fin_cases x <;> fin_cases u <;> norm_num [P_K],
      fun x ↦ by fin_cases x <;> (simp [Fin.sum_univ_two, P_K]; norm_num)⟩
  have hposA : ∀ x u, 0 < P_A x u := fun x u ↦ by fin_cases x <;> fin_cases u <;> norm_num [P_A]
  have hposK : ∀ x u, 0 < P_K x u := fun x u ↦ by fin_cases x <;> fin_cases u <;> norm_num [P_K]
  have hmat : IsMatrixWithinUncertainty P_A P_K Δ := by
    rw [isMatrixWithinUncertainty_iff]
    intro x u
    fin_cases x <;> fin_cases u <;> norm_num [P_A, P_K, Δ]
  have hδ : uncertaintyDeltaRaw P_K Δ = 11 / 10 := by
    refine uncertaintyDeltaRaw_eq_of_pair_fin2 (fun x x' ↦ ?_) ?_
    · classical
      rw [uncertaintyPairDelta_def, Finset.sum_filter, Fin.sum_univ_two]
      fin_cases x <;> fin_cases x' <;> norm_num [P_K, Δ]
    · classical
      rw [uncertaintyPairDelta_def, Finset.sum_filter, Fin.sum_univ_two]
      norm_num [P_K, Δ]
  have hratio : uncertaintyAlphaRatio P_K Δ = 10 / 3 :=
    uncertaintyAlphaRatio_eq_of_bounds (by norm_num)
      (fun x x' u hp ↦ by
        fin_cases x <;> fin_cases x' <;> fin_cases u <;>
          norm_num [P_K, Δ] at hp <;> norm_num [P_K, Δ])
      (x₀ := (0 : Fin 2)) (x₀' := (0 : Fin 2)) (u₀ := (0 : Fin 2))
      (by norm_num [P_K, Δ]) (by norm_num [P_K, Δ])
  have hα : uncertaintyAlpha P_K Δ = Real.log (10 / 3) := by rw [uncertaintyAlpha_apply, hratio]
  have hφ : uncertaintyPhi P_K Δ = 1 := by
    apply le_antisymm
    · rw [uncertaintyPhi_apply]
      refine Finset.sup'_le Finset.univ_nonempty _ fun p _ ↦ ?_
      obtain ⟨S, G, G', hG, hG', _, _, hatt⟩ :=
        exists_attaining_uncertaintyPairPhi (Δ := Δ p.1) (Δ' := Δ p.2) (hP_K p.1) (hP_K p.2)
          (fun _ ↦ by norm_num [Δ]) (fun _ ↦ by norm_num [Δ])
      rw [← hatt]
      linarith [hG.sum_finset_le_one S, hG'.sum_finset_nonneg S]
    · let G : Fin 2 → ℝ := ![1, 0]
      let G' : Fin 2 → ℝ := ![0, 1]
      have hG : IsProbDist G :=
        ⟨fun i ↦ by fin_cases i <;> norm_num [G], by simp [Fin.sum_univ_two, G]⟩
      have hG' : IsProbDist G' :=
        ⟨fun i ↦ by fin_cases i <;> norm_num [G'], by simp [Fin.sum_univ_two, G']⟩
      have hboxG : InUncertaintyBox (P_K 0) (Δ 0) G := fun i ↦ by
        fin_cases i <;> norm_num [P_K, Δ, G]
      have hboxG' : InUncertaintyBox (P_K 1) (Δ 1) G' := fun i ↦ by
        fin_cases i <;> norm_num [P_K, Δ, G']
      have h1 := sum_sub_le_uncertaintyPairPhi hG hG' hboxG hboxG' {(0 : Fin 2)}
      have hlhs : (∑ i ∈ ({0} : Finset (Fin 2)), G i) - ∑ i ∈ ({0} : Finset (Fin 2)), G' i = 1 := by
        norm_num [G, G']
      have h2 : uncertaintyPairPhi (P_K 0) (Δ 0) (P_K 1) (Δ 1) ≤ uncertaintyPhi P_K Δ :=
        Finset.le_sup'
          (f := fun p : Fin 2 × Fin 2 ↦ uncertaintyPairPhi (P_K p.1) (Δ p.1) (P_K p.2) (Δ p.2))
          (Finset.mem_univ (0, 1))
      linarith
  have harg_log :
      (1 + uncertaintyPhi P_K Δ +
          Real.exp (uncertaintyAlpha P_K Δ) * (-1 + uncertaintyDeltaRaw P_K Δ) -
          2 * uncertaintyDeltaRaw P_K Δ) /
        (1 + (-1 + uncertaintyPhi P_K Δ) * Real.exp (uncertaintyAlpha P_K Δ) -
          uncertaintyDeltaRaw P_K Δ) = -4 / 3 := by
    rw [hφ, hδ, hα, Real.exp_log (by norm_num)]
    norm_num
  have harg_raw :
      (1 + uncertaintyPhi P_K Δ +
          Real.exp (uncertaintyAlphaRatio P_K Δ) * (-1 + uncertaintyDeltaRaw P_K Δ) -
          2 * uncertaintyDeltaRaw P_K Δ) /
        (1 + (-1 + uncertaintyPhi P_K Δ) * Real.exp (uncertaintyAlphaRatio P_K Δ) -
          uncertaintyDeltaRaw P_K Δ) < 0 := by
    rw [hφ, hδ, hratio]
    have hexp : (2 : ℝ) < Real.exp (10 / 3) := by
      have h := Real.add_one_lt_exp (by norm_num : (10 / 3 : ℝ) ≠ 0)
      linarith
    have hnum : 0 < 1 + 1 + Real.exp (10 / 3) * (-1 + 11 / 10) - 2 * (11 / 10) := by linarith
    have hden : 1 + (-1 + 1) * Real.exp (10 / 3) - 11 / 10 < 0 := by norm_num
    exact div_neg_of_pos_of_neg hnum hden
  exact ⟨P_A, P_K, Δ, hP_A, hP_K, hposA, hposK, hmat, hδ, hφ, hα, harg_log, harg_raw⟩

/-- Counterexample to the clamped boundary $\hat{\delta} = 1$ with $\hat{\phi} < 1$: for the
strictly positive Markov kernel $P_K = P_A = ((7/10, 3/10), (3/10, 7/10))$ and uncertainty
$\Delta(\cdot, 0) = 3/10$, $\Delta(\cdot, 1) = 1/10$, we have $\hat{\delta} = 1$,
$\hat{\alpha} = \ln 4$, $\hat{\phi} = 3/5 < 1$, and $\hat{\beta} = -\ln 4 = -\hat{\alpha}$;
at privacy budget $\varepsilon = \ln 2$ the second branch of `dependencyTriadCPL` is selected
($e^{\hat{\alpha}} - 1 - \hat{\delta}(e^\varepsilon - 1) = 2 > 0$) yet both numerator and
denominator vanish simultaneously ($0 / 0$). -/
theorem counterexample_thm48_clamped_delta_one_singular :
    ∃ (P_K Δ : Fin 2 → Fin 2 → ℝ),
      IsDiscreteMarkovKernel P_K ∧ (∀ x u, 0 < P_K x u) ∧ (∀ x u, 0 < Δ x u) ∧
      uncertaintyDelta P_K Δ = 1 ∧
      uncertaintyAlpha P_K Δ = Real.log 4 ∧
      uncertaintyPhi P_K Δ = 3 / 5 ∧
      uncertaintyBeta P_K Δ = -Real.log 4 ∧
      0 < Real.exp (uncertaintyAlpha P_K Δ) - 1 -
        uncertaintyDelta P_K Δ * (Real.exp (Real.log 2) - 1) ∧
      (Real.exp (uncertaintyAlpha P_K Δ) + uncertaintyDelta P_K Δ -
          Real.exp (uncertaintyAlpha P_K Δ) * uncertaintyDelta P_K Δ -
          uncertaintyDelta P_K Δ * Real.exp (Real.log 2) +
          Real.exp (uncertaintyAlpha P_K Δ + Real.log 2) *
            (-1 + Real.exp (uncertaintyBeta P_K Δ) + uncertaintyDelta P_K Δ) - 1 = 0) ∧
      (uncertaintyDelta P_K Δ * (Real.exp (Real.log 2) - 1) - Real.exp (Real.log 2) +
          Real.exp (uncertaintyBeta P_K Δ) *
            (-1 + Real.exp (uncertaintyAlpha P_K Δ) + uncertaintyDelta P_K Δ +
              Real.exp (Real.log 2) - uncertaintyDelta P_K Δ * Real.exp (Real.log 2)) = 0) := by
  let P_K : Fin 2 → Fin 2 → ℝ :=
    fun x ↦ if x = 0 then ![7 / 10, 3 / 10] else ![3 / 10, 7 / 10]
  let Δ : Fin 2 → Fin 2 → ℝ := fun _ u ↦ if u = 0 then 3 / 10 else 1 / 10
  have hP_K : IsDiscreteMarkovKernel P_K := by
    rw [isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
    refine ⟨fun x u ↦ by fin_cases x <;> fin_cases u <;> norm_num [P_K],
      fun x ↦ by fin_cases x <;> (simp [Fin.sum_univ_two, P_K]; norm_num)⟩
  have hposK : ∀ x u, 0 < P_K x u := fun x u ↦ by fin_cases x <;> fin_cases u <;> norm_num [P_K]
  have hposΔ : ∀ x u, 0 < Δ x u := fun x u ↦ by fin_cases x <;> fin_cases u <;> norm_num [Δ]
  have hδraw : uncertaintyDeltaRaw P_K Δ = 1 := by
    refine uncertaintyDeltaRaw_eq_of_pair_fin2 (fun x x' ↦ ?_) ?_
    · classical
      rw [uncertaintyPairDelta_def, Finset.sum_filter, Fin.sum_univ_two]
      fin_cases x <;> fin_cases x' <;> norm_num [P_K, Δ]
    · classical
      rw [uncertaintyPairDelta_def, Finset.sum_filter, Fin.sum_univ_two]
      norm_num [P_K, Δ]
  have hδ : uncertaintyDelta P_K Δ = 1 := by rw [uncertaintyDelta_apply, hδraw, min_self]
  have hratio : uncertaintyAlphaRatio P_K Δ = 4 :=
    uncertaintyAlphaRatio_eq_of_bounds (by norm_num)
      (fun x x' u hp ↦ by
        fin_cases x <;> fin_cases x' <;> fin_cases u <;>
          norm_num [P_K, Δ] at hp <;> norm_num [P_K, Δ])
      (x₀ := (1 : Fin 2)) (x₀' := (0 : Fin 2)) (u₀ := (1 : Fin 2))
      (by norm_num [P_K, Δ]) (by norm_num [P_K, Δ])
  have hα : uncertaintyAlpha P_K Δ = Real.log 4 := by rw [uncertaintyAlpha_apply, hratio]
  have hφ : uncertaintyPhi P_K Δ = 3 / 5 := by
    apply le_antisymm
    · rw [uncertaintyPhi_apply]
      refine Finset.sup'_le Finset.univ_nonempty _ fun p _ ↦ ?_
      obtain ⟨S, G, G', hG, hG', hboxG, hboxG', hatt⟩ :=
        exists_attaining_uncertaintyPairPhi (Δ := Δ p.1) (Δ' := Δ p.2) (hP_K p.1) (hP_K p.2)
          (fun u ↦ (hposΔ p.1 u).le) (fun u ↦ (hposΔ p.2 u).le)
      rw [← hatt]
      have hG1_lo := hboxG.sub_le (1 : Fin 2)
      have hG1_hi := hboxG.le_add (1 : Fin 2)
      have hG'1_lo := hboxG'.sub_le (1 : Fin 2)
      have hG'1_hi := hboxG'.le_add (1 : Fin 2)
      have hsumG : G 0 + G 1 = 1 := by simpa [Fin.sum_univ_two] using hG.sum_eq_one
      have hsumG' : G' 0 + G' 1 = 1 := by simpa [Fin.sum_univ_two] using hG'.sum_eq_one
      have hS_cases : S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = Finset.univ := by
        by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S
        · exact Or.inr (Or.inr (Or.inr (by ext i; fin_cases i <;> simp [h0, h1])))
        · exact Or.inr (Or.inl (by ext i; fin_cases i <;> simp [h0, h1]))
        · exact Or.inr (Or.inr (Or.inl (by ext i; fin_cases i <;> simp [h0, h1])))
        · exact Or.inl (by ext i; fin_cases i <;> simp [h0, h1])
      rcases p with ⟨x, x'⟩
      rcases hS_cases with rfl | rfl | rfl | rfl
      · norm_num
      · simp only [Finset.sum_singleton]
        fin_cases x <;> fin_cases x' <;> norm_num [P_K, Δ] at hG1_lo hG1_hi hG'1_lo hG'1_hi <;>
          linarith
      · simp only [Finset.sum_singleton]
        fin_cases x <;> fin_cases x' <;> norm_num [P_K, Δ] at hG1_lo hG1_hi hG'1_lo hG'1_hi <;>
          linarith
      · rw [hG.sum_eq_one, hG'.sum_eq_one]; norm_num
    · let G : Fin 2 → ℝ := ![4 / 5, 1 / 5]
      let G' : Fin 2 → ℝ := ![1 / 5, 4 / 5]
      have hG : IsProbDist G :=
        ⟨fun i ↦ by fin_cases i <;> norm_num [G], by simp [Fin.sum_univ_two, G]; norm_num⟩
      have hG' : IsProbDist G' :=
        ⟨fun i ↦ by fin_cases i <;> norm_num [G'], by simp [Fin.sum_univ_two, G']; norm_num⟩
      have hboxG : InUncertaintyBox (P_K 0) (Δ 0) G := fun i ↦ by
        fin_cases i <;> norm_num [P_K, Δ, G]
      have hboxG' : InUncertaintyBox (P_K 1) (Δ 1) G' := fun i ↦ by
        fin_cases i <;> norm_num [P_K, Δ, G']
      have h1 := sum_sub_le_uncertaintyPairPhi hG hG' hboxG hboxG' {(0 : Fin 2)}
      have hlhs :
          (∑ i ∈ ({0} : Finset (Fin 2)), G i) - ∑ i ∈ ({0} : Finset (Fin 2)), G' i = 3 / 5 := by
        norm_num [G, G']
      have h2 : uncertaintyPairPhi (P_K 0) (Δ 0) (P_K 1) (Δ 1) ≤ uncertaintyPhi P_K Δ :=
        Finset.le_sup'
          (f := fun p : Fin 2 × Fin 2 ↦ uncertaintyPairPhi (P_K p.1) (Δ p.1) (P_K p.2) (Δ p.2))
          (Finset.mem_univ (0, 1))
      linarith
  have hβ : uncertaintyBeta P_K Δ = -Real.log 4 := by
    rw [uncertaintyBeta_apply, limitCalibratedBeta_apply, hα, hδ, hφ, Real.exp_log (by norm_num)]
    have hval : (1 + (3 : ℝ) / 5 + 4 * (-1 + 1) - 2 * 1) / (1 + (-1 + 3 / 5) * 4 - 1) =
        (4 : ℝ)⁻¹ := by norm_num
    rw [hval, Real.log_inv]
  have hbranch :
      0 < Real.exp (uncertaintyAlpha P_K Δ) - 1 -
        uncertaintyDelta P_K Δ * (Real.exp (Real.log 2) - 1) := by
    rw [hα, hδ, Real.exp_log (by norm_num), Real.exp_log (by norm_num)]
    norm_num
  have hnum0 :
      Real.exp (uncertaintyAlpha P_K Δ) + uncertaintyDelta P_K Δ -
        Real.exp (uncertaintyAlpha P_K Δ) * uncertaintyDelta P_K Δ -
        uncertaintyDelta P_K Δ * Real.exp (Real.log 2) +
        Real.exp (uncertaintyAlpha P_K Δ + Real.log 2) *
          (-1 + Real.exp (uncertaintyBeta P_K Δ) + uncertaintyDelta P_K Δ) - 1 = 0 := by
    rw [hα, hδ, hβ, Real.exp_add, Real.exp_neg, Real.exp_log (by norm_num),
      Real.exp_log (by norm_num)]
    norm_num
  have hden0 :
      uncertaintyDelta P_K Δ * (Real.exp (Real.log 2) - 1) - Real.exp (Real.log 2) +
        Real.exp (uncertaintyBeta P_K Δ) *
          (-1 + Real.exp (uncertaintyAlpha P_K Δ) + uncertaintyDelta P_K Δ +
            Real.exp (Real.log 2) - uncertaintyDelta P_K Δ * Real.exp (Real.log 2)) = 0 := by
    rw [hα, hδ, hβ, Real.exp_neg, Real.exp_log (by norm_num), Real.exp_log (by norm_num)]
    norm_num
  exact ⟨P_K, Δ, hP_K, hposK, hposΔ, hδ, hα, hφ, hβ, hbranch, hnum0, hden0⟩

/-- Counterexample showing that the McCormick LP relaxation can exceed the pole threshold of
`limitCalibratedBeta` even on strictly positive Markov kernels with probability-clamped boxes and
$\hat{\delta}_{\mathrm{raw}} < 1$: for $P_K = ((5/12, 5/12, 1/6), (1/6, 5/12, 5/12))$ and
$\Delta \equiv 2/5$, we have $\hat{\delta}_{\mathrm{raw}} = 49/60 < 1$ and
$\hat{\alpha} = \ln 49 > 0$, yet the clamped McCormick LP has a feasible solution
$(Z, P_K(0), P_K(1))$ with objective $\varphi_{\mathrm{LP}} = \sum_i Z_i = 907/820 > 1$, making
the numerator of $\hat{\beta}$ strictly negative ($-5234/615 < 0$) and the denominator strictly
positive ($662/123 > 0$). -/
theorem counterexample_mccormick_lp_neg_log_arg :
    ∃ (P_K Δ : Fin 2 → Fin 3 → ℝ) (Z : Fin 3 → ℝ),
      IsDiscreteMarkovKernel P_K ∧ (∀ x u, 0 < P_K x u) ∧ (∀ x u, 0 < Δ x u) ∧
      uncertaintyDeltaRaw P_K Δ = 49 / 60 ∧
      uncertaintyAlpha P_K Δ = Real.log 49 ∧
      IsMcCormickFeasible (boxLower (P_K 0) (Δ 0)) (boxUpper (P_K 0) (Δ 0))
        (boxLower (P_K 1) (Δ 1)) (boxUpper (P_K 1) (Δ 1)) Z (P_K 0) (P_K 1) ∧
      (∑ u : Fin 3, Z u) = 907 / 820 ∧
      1 + (∑ u : Fin 3, Z u) +
          Real.exp (uncertaintyAlpha P_K Δ) * (-1 + uncertaintyDelta P_K Δ) -
          2 * uncertaintyDelta P_K Δ < 0 ∧
      0 < 1 + (-1 + ∑ u : Fin 3, Z u) * Real.exp (uncertaintyAlpha P_K Δ) -
          uncertaintyDelta P_K Δ := by
  let P_K : Fin 2 → Fin 3 → ℝ :=
    fun x ↦ if x = 0 then ![5 / 12, 5 / 12, 1 / 6] else ![1 / 6, 5 / 12, 5 / 12]
  let Δ : Fin 2 → Fin 3 → ℝ := fun _ _ ↦ 2 / 5
  let Z : Fin 3 → ℝ :=
    mccormickEnvelope (boxLower (P_K 0) (Δ 0)) (boxUpper (P_K 0) (Δ 0))
      (boxLower (P_K 1) (Δ 1)) (boxUpper (P_K 1) (Δ 1)) (P_K 0) (P_K 1)
  have hP_K : IsDiscreteMarkovKernel P_K := by
    rw [isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
    refine ⟨fun x u ↦ by fin_cases x <;> fin_cases u <;> norm_num [P_K],
      fun x ↦ by fin_cases x <;> (simp [Fin.sum_univ_three, P_K]; norm_num)⟩
  have hposK : ∀ x u, 0 < P_K x u := fun x u ↦ by fin_cases x <;> fin_cases u <;> norm_num [P_K]
  have hposΔ : ∀ x u, 0 < Δ x u := fun x u ↦ by norm_num [Δ]
  have hδraw : uncertaintyDeltaRaw P_K Δ = 49 / 60 := by
    refine uncertaintyDeltaRaw_eq_of_pair_fin2 (fun x x' ↦ ?_) ?_
    · classical
      rw [uncertaintyPairDelta_def, Finset.sum_filter, Fin.sum_univ_three]
      fin_cases x <;> fin_cases x' <;> norm_num [P_K, Δ]
    · classical
      rw [uncertaintyPairDelta_def, Finset.sum_filter, Fin.sum_univ_three]
      norm_num [P_K, Δ]
  have hδ : uncertaintyDelta P_K Δ = 49 / 60 := by
    rw [uncertaintyDelta_apply, hδraw]
    norm_num
  have hratio : uncertaintyAlphaRatio P_K Δ = 49 :=
    uncertaintyAlphaRatio_eq_of_bounds (by norm_num)
      (fun x x' u hp ↦ by
        fin_cases x <;> fin_cases x' <;> fin_cases u <;>
          norm_num [P_K, Δ] at hp <;> norm_num [P_K, Δ])
      (x₀ := (0 : Fin 2)) (x₀' := (0 : Fin 2)) (u₀ := (0 : Fin 3))
      (by norm_num [P_K, Δ]) (by norm_num [P_K, Δ])
  have hα : uncertaintyAlpha P_K Δ = Real.log 49 := by rw [uncertaintyAlpha_apply, hratio]
  have hfeas : IsMcCormickFeasible (boxLower (P_K 0) (Δ 0)) (boxUpper (P_K 0) (Δ 0))
      (boxLower (P_K 1) (Δ 1)) (boxUpper (P_K 1) (Δ 1)) Z (P_K 0) (P_K 1) := by
    have h0 := mem_boxLower_boxUpper (hP_K 0) (inUncertaintyBox_self fun u ↦ (hposΔ 0 u).le)
    have h1 := mem_boxLower_boxUpper (hP_K 1) (inUncertaintyBox_self fun u ↦ (hposΔ 1 u).le)
    exact ⟨fun u ↦ ⟨le_trans (le_max_left 0 _)
      (max_zero_sub_le_mccormickEnvelope (h0 u) (h1 u)), le_rfl⟩,
      h0, (hP_K 0).sum_eq_one, h1, (hP_K 1).sum_eq_one⟩
  have hsumZ : ∑ u : Fin 3, Z u = 907 / 820 := by
    simp only [Fin.sum_univ_three, Z, mccormickEnvelope_apply, mccormickMPlus_apply,
      mccormickMMinus_apply, boxLower_apply, boxUpper_apply]
    norm_num [P_K, Δ]
  have hnum_neg :
      1 + (∑ u : Fin 3, Z u) +
        Real.exp (uncertaintyAlpha P_K Δ) * (-1 + uncertaintyDelta P_K Δ) -
        2 * uncertaintyDelta P_K Δ < 0 := by
    rw [hsumZ, hα, hδ, Real.exp_log (by norm_num)]
    norm_num
  have hden_pos :
      0 < 1 + (-1 + ∑ u : Fin 3, Z u) * Real.exp (uncertaintyAlpha P_K Δ) -
        uncertaintyDelta P_K Δ := by
    rw [hsumZ, hα, hδ, Real.exp_log (by norm_num)]
    norm_num
  exact ⟨P_K, Δ, Z, hP_K, hposK, hposΔ, hδraw, hα, hfeas, hsumZ, hnum_neg, hden_pos⟩

private lemma fin3_subset_cases (S : Finset (Fin 3)) :
    S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = {2} ∨ S = {0, 1} ∨ S = {0, 2} ∨ S = {1, 2} ∨
      S = Finset.univ := by
  by_cases h0 : (0 : Fin 3) ∈ S <;> by_cases h1 : (1 : Fin 3) ∈ S <;>
      by_cases h2 : (2 : Fin 3) ∈ S
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by
      ext i; fin_cases i <;> simp [h0, h1, h2])))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by
      ext i; fin_cases i <;> simp [h0, h1, h2])))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by
      ext i; fin_cases i <;> simp [h0, h1, h2]))))))
  · exact Or.inr (Or.inl (by ext i; fin_cases i <;> simp [h0, h1, h2]))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by
      ext i; fin_cases i <;> simp [h0, h1, h2])))))))
  · exact Or.inr (Or.inr (Or.inl (by ext i; fin_cases i <;> simp [h0, h1, h2])))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (by ext i; fin_cases i <;> simp [h0, h1, h2]))))
  · exact Or.inl (by ext i; fin_cases i <;> simp [h0, h1, h2])

private noncomputable def corJ1P₁ : Fin 2 → Fin 3 → ℝ :=
  fun x ↦ if x = 0 then ![1 / 5, 1 / 5, 3 / 5] else ![3 / 10, 1 / 10, 3 / 5]

private noncomputable def corJ1Δ₁ : Fin 2 → Fin 3 → ℝ :=
  fun x ↦ if x = 0 then ![1 / 5, 1 / 5, 3 / 10] else ![3 / 10, 1 / 10, 3 / 10]

private noncomputable def corJ1P₂ : Fin 2 → Fin 3 → ℝ :=
  fun x ↦ if x = 0 then ![2 / 5, 1 / 10, 1 / 2] else ![3 / 8, 1 / 8, 1 / 2]

private noncomputable def corJ1Δ₂ : Fin 2 → Fin 3 → ℝ :=
  fun x ↦ if x = 0 then ![2 / 5, 3 / 40, 1 / 40] else ![3 / 8, 1 / 10, 1 / 40]

private lemma corJ1_hP₁ : IsDiscreteMarkovKernel corJ1P₁ := by
  rw [isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
  refine ⟨fun x u ↦ by fin_cases x <;> fin_cases u <;> norm_num [corJ1P₁],
    fun x ↦ by fin_cases x <;> (simp [Fin.sum_univ_three, corJ1P₁]; norm_num)⟩

private lemma corJ1_hP₂ : IsDiscreteMarkovKernel corJ1P₂ := by
  rw [isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
  refine ⟨fun x u ↦ by fin_cases x <;> fin_cases u <;> norm_num [corJ1P₂],
    fun x ↦ by fin_cases x <;> (simp [Fin.sum_univ_three, corJ1P₂]; norm_num)⟩

private lemma corJ1_hposΔ₁ : ∀ x u, 0 < corJ1Δ₁ x u :=
  fun x u ↦ by fin_cases x <;> fin_cases u <;> norm_num [corJ1Δ₁]

private lemma corJ1_hposΔ₂ : ∀ x u, 0 < corJ1Δ₂ x u :=
  fun x u ↦ by fin_cases x <;> fin_cases u <;> norm_num [corJ1Δ₂]

private lemma corJ1_hφ₁ : uncertaintyPhi corJ1P₁ corJ1Δ₁ = 3 / 5 := by
  apply le_antisymm
  · rw [uncertaintyPhi_apply]
    refine Finset.sup'_le Finset.univ_nonempty _ fun ⟨x, x'⟩ _ ↦ ?_
    obtain ⟨S, G, G', hG, hG', hboxG, hboxG', hatt⟩ :=
      exists_attaining_uncertaintyPairPhi (Δ := corJ1Δ₁ x) (Δ' := corJ1Δ₁ x')
        (corJ1_hP₁ x) (corJ1_hP₁ x')
        (fun u ↦ (corJ1_hposΔ₁ x u).le) (fun u ↦ (corJ1_hposΔ₁ x' u).le)
    rw [← hatt]
    have hG0 := hG.nonneg 0; have hG1 := hG.nonneg 1
    have hG'0 := hG'.nonneg 0; have hG'1 := hG'.nonneg 1
    have hG0_hi := hboxG.le_add 0; have hG1_hi := hboxG.le_add 1
    have hG2_lo := hboxG.sub_le 2; have hG2_hi := hboxG.le_add 2
    have hG'0_hi := hboxG'.le_add 0; have hG'1_hi := hboxG'.le_add 1
    have hG'2_lo := hboxG'.sub_le 2; have hG'2_hi := hboxG'.le_add 2
    have hsumG : G 0 + G 1 + G 2 = 1 := by simpa [Fin.sum_univ_three] using hG.sum_eq_one
    have hsumG' : G' 0 + G' 1 + G' 2 = 1 := by simpa [Fin.sum_univ_three] using hG'.sum_eq_one
    rcases fin3_subset_cases S with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · simp only [Finset.sum_singleton]
      fin_cases x <;> fin_cases x' <;> norm_num [corJ1P₁, corJ1Δ₁] at hG0_hi <;> linarith
    · simp only [Finset.sum_singleton]
      fin_cases x <;> fin_cases x' <;> norm_num [corJ1P₁, corJ1Δ₁] at hG1_hi <;> linarith
    · simp only [Finset.sum_singleton]
      fin_cases x <;> fin_cases x' <;> norm_num [corJ1P₁, corJ1Δ₁] at hG2_hi hG'2_lo <;> linarith
    · have hS01 : ∀ f : Fin 3 → ℝ, ∑ i ∈ ({0, 1} : Finset (Fin 3)), f i = f 0 + f 1 := by
        intro f; simp
      rw [hS01 G, hS01 G']
      fin_cases x <;> fin_cases x' <;> norm_num [corJ1P₁, corJ1Δ₁] at hG2_lo hG'2_hi <;> linarith
    · have hS02 : ∀ f : Fin 3 → ℝ, ∑ i ∈ ({0, 2} : Finset (Fin 3)), f i = f 0 + f 2 := by
        intro f; simp
      rw [hS02 G, hS02 G']
      fin_cases x <;> fin_cases x' <;> norm_num [corJ1P₁, corJ1Δ₁] at hG'1_hi <;> linarith
    · have hS12 : ∀ f : Fin 3 → ℝ, ∑ i ∈ ({1, 2} : Finset (Fin 3)), f i = f 1 + f 2 := by
        intro f; simp
      rw [hS12 G, hS12 G']
      fin_cases x <;> fin_cases x' <;> norm_num [corJ1P₁, corJ1Δ₁] at hG'0_hi <;> linarith
    · rw [hG.sum_eq_one, hG'.sum_eq_one]; norm_num
  · let G : Fin 3 → ℝ := ![1 / 10, 0, 9 / 10]
    let G' : Fin 3 → ℝ := ![2 / 5, 3 / 10, 3 / 10]
    have hG : IsProbDist G :=
      ⟨fun i ↦ by fin_cases i <;> norm_num [G], by simp [Fin.sum_univ_three, G]; norm_num⟩
    have hG' : IsProbDist G' :=
      ⟨fun i ↦ by fin_cases i <;> norm_num [G'], by simp [Fin.sum_univ_three, G']; norm_num⟩
    have hboxG : InUncertaintyBox (corJ1P₁ 0) (corJ1Δ₁ 0) G := fun i ↦ by
      fin_cases i <;> norm_num [corJ1P₁, corJ1Δ₁, G]
    have hboxG' : InUncertaintyBox (corJ1P₁ 0) (corJ1Δ₁ 0) G' := fun i ↦ by
      fin_cases i <;> norm_num [corJ1P₁, corJ1Δ₁, G']
    have h1 := sum_sub_le_uncertaintyPairPhi hG hG' hboxG hboxG' {(2 : Fin 3)}
    have hlhs :
        (∑ i ∈ ({2} : Finset (Fin 3)), G i) - ∑ i ∈ ({2} : Finset (Fin 3)), G' i = 3 / 5 := by
      norm_num [G, G']
    have h2 : uncertaintyPairPhi (corJ1P₁ 0) (corJ1Δ₁ 0) (corJ1P₁ 0) (corJ1Δ₁ 0) ≤
        uncertaintyPhi corJ1P₁ corJ1Δ₁ :=
      Finset.le_sup'
        (f := fun p : Fin 2 × Fin 2 ↦
          uncertaintyPairPhi (corJ1P₁ p.1) (corJ1Δ₁ p.1) (corJ1P₁ p.2) (corJ1Δ₁ p.2))
        (Finset.mem_univ (0, 0))
    linarith

private lemma corJ1_hφ₂ : uncertaintyPhi corJ1P₂ corJ1Δ₂ = 1 / 4 := by
  apply le_antisymm
  · rw [uncertaintyPhi_apply]
    refine Finset.sup'_le Finset.univ_nonempty _ fun ⟨x, x'⟩ _ ↦ ?_
    obtain ⟨S, G, G', hG, hG', hboxG, hboxG', hatt⟩ :=
      exists_attaining_uncertaintyPairPhi (Δ := corJ1Δ₂ x) (Δ' := corJ1Δ₂ x')
        (corJ1_hP₂ x) (corJ1_hP₂ x')
        (fun u ↦ (corJ1_hposΔ₂ x u).le) (fun u ↦ (corJ1_hposΔ₂ x' u).le)
    rw [← hatt]
    have hG1_lo := hboxG.sub_le 1; have hG1_hi := hboxG.le_add 1
    have hG2_lo := hboxG.sub_le 2; have hG2_hi := hboxG.le_add 2
    have hG'1_lo := hboxG'.sub_le 1; have hG'1_hi := hboxG'.le_add 1
    have hG'2_lo := hboxG'.sub_le 2; have hG'2_hi := hboxG'.le_add 2
    have hsumG : G 0 + G 1 + G 2 = 1 := by simpa [Fin.sum_univ_three] using hG.sum_eq_one
    have hsumG' : G' 0 + G' 1 + G' 2 = 1 := by simpa [Fin.sum_univ_three] using hG'.sum_eq_one
    rcases fin3_subset_cases S with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · simp only [Finset.sum_singleton]
      fin_cases x <;> fin_cases x' <;>
        norm_num [corJ1P₂, corJ1Δ₂] at hG1_lo hG2_lo hG'1_hi hG'2_hi <;> linarith
    · simp only [Finset.sum_singleton]
      fin_cases x <;> fin_cases x' <;> norm_num [corJ1P₂, corJ1Δ₂] at hG1_hi hG'1_lo <;> linarith
    · simp only [Finset.sum_singleton]
      fin_cases x <;> fin_cases x' <;> norm_num [corJ1P₂, corJ1Δ₂] at hG2_hi hG'2_lo <;> linarith
    · have hS01 : ∀ f : Fin 3 → ℝ, ∑ i ∈ ({0, 1} : Finset (Fin 3)), f i = f 0 + f 1 := by
        intro f; simp
      rw [hS01 G, hS01 G']
      fin_cases x <;> fin_cases x' <;> norm_num [corJ1P₂, corJ1Δ₂] at hG2_lo hG'2_hi <;> linarith
    · have hS02 : ∀ f : Fin 3 → ℝ, ∑ i ∈ ({0, 2} : Finset (Fin 3)), f i = f 0 + f 2 := by
        intro f; simp
      rw [hS02 G, hS02 G']
      fin_cases x <;> fin_cases x' <;> norm_num [corJ1P₂, corJ1Δ₂] at hG1_lo hG'1_hi <;> linarith
    · have hS12 : ∀ f : Fin 3 → ℝ, ∑ i ∈ ({1, 2} : Finset (Fin 3)), f i = f 1 + f 2 := by
        intro f; simp
      rw [hS12 G, hS12 G']
      fin_cases x <;> fin_cases x' <;>
        norm_num [corJ1P₂, corJ1Δ₂] at hG1_hi hG2_hi hG'1_lo hG'2_lo <;> linarith
    · rw [hG.sum_eq_one, hG'.sum_eq_one]; norm_num
  · let G : Fin 3 → ℝ := ![1 / 2, 1 / 40, 19 / 40]
    let G' : Fin 3 → ℝ := ![1 / 4, 9 / 40, 21 / 40]
    have hG : IsProbDist G :=
      ⟨fun i ↦ by fin_cases i <;> norm_num [G], by simp [Fin.sum_univ_three, G]; norm_num⟩
    have hG' : IsProbDist G' :=
      ⟨fun i ↦ by fin_cases i <;> norm_num [G'], by simp [Fin.sum_univ_three, G']; norm_num⟩
    have hboxG : InUncertaintyBox (corJ1P₂ 0) (corJ1Δ₂ 0) G := fun i ↦ by
      fin_cases i <;> norm_num [corJ1P₂, corJ1Δ₂, G]
    have hboxG' : InUncertaintyBox (corJ1P₂ 1) (corJ1Δ₂ 1) G' := fun i ↦ by
      fin_cases i <;> norm_num [corJ1P₂, corJ1Δ₂, G']
    have h1 := sum_sub_le_uncertaintyPairPhi hG hG' hboxG hboxG' {(0 : Fin 3)}
    have hlhs :
        (∑ i ∈ ({0} : Finset (Fin 3)), G i) - ∑ i ∈ ({0} : Finset (Fin 3)), G' i = 1 / 4 := by
      norm_num [G, G']
    have h2 : uncertaintyPairPhi (corJ1P₂ 0) (corJ1Δ₂ 0) (corJ1P₂ 1) (corJ1Δ₂ 1) ≤
        uncertaintyPhi corJ1P₂ corJ1Δ₂ :=
      Finset.le_sup'
        (f := fun p : Fin 2 × Fin 2 ↦
          uncertaintyPairPhi (corJ1P₂ p.1) (corJ1Δ₂ p.1) (corJ1P₂ p.2) (corJ1Δ₂ p.2))
        (Finset.mem_univ (0, 1))
    linarith

/-- Counterexample showing that Corollary J.1 (Appendix J, `main.tex:654-656`)
fails without the nonnegativity hypothesis $\beta_1, \beta_2 \ge 0$, even on genuine well-posed
Definition 5.1 Dependency Budgets with strictly positive discrete Markov kernels, distinct
conditional rows, and $\hat{\delta}_{\mathrm{raw}} < 1$: for $(P_1, \Delta_1)$ and
$(P_2, \Delta_2)$ on `Fin 2 → Fin 3 → ℝ`, we have
$(\hat{\alpha}_1, \hat{\beta}_1, \hat{\delta}_1) = (\ln 3, \ln(3/5), 4/5)$ and
$(\hat{\alpha}_2, \hat{\beta}_2, \hat{\delta}_2) = (\ln 9, \ln(43/131), 4/5)$ with
$\hat{\beta}_2 < \hat{\beta}_1 < 0$, yet at $\varepsilon = \ln 3 > 0$ the componentwise maximum
$(\max(\hat{\alpha}_1, \hat{\alpha}_2), \max(\hat{\beta}_1, \hat{\beta}_2),
\max(\hat{\delta}_1, \hat{\delta}_2)) = (\ln 9, \ln(3/5), 4/5)$ yields
$\mathrm{dependencyTriadCPL} = \ln(125/53) < \ln(5/2) =
\mathrm{dependencyTriadCPL}(\hat{\alpha}_1, \hat{\beta}_1, \hat{\delta}_1, \ln 3)$. -/
theorem counterexample_corJ1_neg_beta :
    ∃ (P₁ Δ₁ P₂ Δ₂ : Fin 2 → Fin 3 → ℝ),
      IsDiscreteMarkovKernel P₁ ∧ IsDiscreteMarkovKernel P₂ ∧
      P₁ 0 ≠ P₁ 1 ∧ P₂ 0 ≠ P₂ 1 ∧
      (∀ x u, 0 < P₁ x u) ∧ (∀ x u, 0 < Δ₁ x u) ∧
      (∀ x u, 0 < P₂ x u) ∧ (∀ x u, 0 < Δ₂ x u) ∧
      0 < uncertaintyAlpha P₁ Δ₁ ∧ uncertaintyDeltaRaw P₁ Δ₁ < 1 ∧
      0 < uncertaintyAlpha P₂ Δ₂ ∧ uncertaintyDeltaRaw P₂ Δ₂ < 1 ∧
      uncertaintyBeta P₁ Δ₁ < 0 ∧ uncertaintyBeta P₂ Δ₂ < 0 ∧
      dependencyTriadCPL (max (uncertaintyAlpha P₁ Δ₁) (uncertaintyAlpha P₂ Δ₂))
        (max (uncertaintyBeta P₁ Δ₁) (uncertaintyBeta P₂ Δ₂))
        (max (uncertaintyDelta P₁ Δ₁) (uncertaintyDelta P₂ Δ₂)) (Real.log 3) <
      dependencyTriadCPL (uncertaintyAlpha P₁ Δ₁) (uncertaintyBeta P₁ Δ₁)
        (uncertaintyDelta P₁ Δ₁) (Real.log 3) := by
  have hne₁ : corJ1P₁ 0 ≠ corJ1P₁ 1 := fun h ↦ by
    have h0 := congr_fun h 0; norm_num [corJ1P₁] at h0
  have hne₂ : corJ1P₂ 0 ≠ corJ1P₂ 1 := fun h ↦ by
    have h0 := congr_fun h 0; norm_num [corJ1P₂] at h0
  have hposP₁ : ∀ x u, 0 < corJ1P₁ x u := fun x u ↦ by
    fin_cases x <;> fin_cases u <;> norm_num [corJ1P₁]
  have hposP₂ : ∀ x u, 0 < corJ1P₂ x u := fun x u ↦ by
    fin_cases x <;> fin_cases u <;> norm_num [corJ1P₂]
  have hδ₁raw : uncertaintyDeltaRaw corJ1P₁ corJ1Δ₁ = 4 / 5 := by
    refine uncertaintyDeltaRaw_eq_of_pair_fin2 (fun x x' ↦ ?_) ?_
    · classical
      rw [uncertaintyPairDelta_def, Finset.sum_filter, Fin.sum_univ_three]
      fin_cases x <;> fin_cases x' <;> norm_num [corJ1P₁, corJ1Δ₁]
    · classical
      rw [uncertaintyPairDelta_def, Finset.sum_filter, Fin.sum_univ_three]
      norm_num [corJ1P₁, corJ1Δ₁]
  have hδ₁ : uncertaintyDelta corJ1P₁ corJ1Δ₁ = 4 / 5 := by
    rw [uncertaintyDelta_apply, hδ₁raw]; norm_num
  have hδ₂raw : uncertaintyDeltaRaw corJ1P₂ corJ1Δ₂ = 4 / 5 := by
    refine uncertaintyDeltaRaw_eq_of_pair_fin2 (fun x x' ↦ ?_) ?_
    · classical
      rw [uncertaintyPairDelta_def, Finset.sum_filter, Fin.sum_univ_three]
      fin_cases x <;> fin_cases x' <;> norm_num [corJ1P₂, corJ1Δ₂]
    · classical
      rw [uncertaintyPairDelta_def, Finset.sum_filter, Fin.sum_univ_three]
      norm_num [corJ1P₂, corJ1Δ₂]
  have hδ₂ : uncertaintyDelta corJ1P₂ corJ1Δ₂ = 4 / 5 := by
    rw [uncertaintyDelta_apply, hδ₂raw]; norm_num
  have hα₁ : uncertaintyAlpha corJ1P₁ corJ1Δ₁ = Real.log 3 := by
    rw [uncertaintyAlpha_apply, uncertaintyAlphaRatio_eq_of_bounds (c := 3) (by norm_num)
      (fun x x' u hp ↦ by
        fin_cases x <;> fin_cases x' <;> fin_cases u <;>
          norm_num [corJ1P₁, corJ1Δ₁] at hp <;> norm_num [corJ1P₁, corJ1Δ₁])
      (x₀ := (0 : Fin 2)) (x₀' := (0 : Fin 2)) (u₀ := (2 : Fin 3))
      (by norm_num [corJ1P₁, corJ1Δ₁]) (by norm_num [corJ1P₁, corJ1Δ₁])]
  have hα₂ : uncertaintyAlpha corJ1P₂ corJ1Δ₂ = Real.log 9 := by
    rw [uncertaintyAlpha_apply, uncertaintyAlphaRatio_eq_of_bounds (c := 9) (by norm_num)
      (fun x x' u hp ↦ by
        fin_cases x <;> fin_cases x' <;> fin_cases u <;>
          norm_num [corJ1P₂, corJ1Δ₂] at hp <;> norm_num [corJ1P₂, corJ1Δ₂])
      (x₀ := (1 : Fin 2)) (x₀' := (0 : Fin 2)) (u₀ := (1 : Fin 3))
      (by norm_num [corJ1P₂, corJ1Δ₂]) (by norm_num [corJ1P₂, corJ1Δ₂])]
  have hβ₁ : uncertaintyBeta corJ1P₁ corJ1Δ₁ = Real.log (3 / 5) := by
    rw [uncertaintyBeta_apply, limitCalibratedBeta_apply, hα₁, hδ₁, corJ1_hφ₁,
      Real.exp_log (by norm_num)]
    congr 1; norm_num
  have hβ₂ : uncertaintyBeta corJ1P₂ corJ1Δ₂ = Real.log (43 / 131) := by
    rw [uncertaintyBeta_apply, limitCalibratedBeta_apply, hα₂, hδ₂, corJ1_hφ₂,
      Real.exp_log (by norm_num)]
    congr 1; norm_num
  have hmax_α :
      max (uncertaintyAlpha corJ1P₁ corJ1Δ₁) (uncertaintyAlpha corJ1P₂ corJ1Δ₂) = Real.log 9 := by
    rw [hα₁, hα₂, max_eq_right (Real.log_le_log (by norm_num) (by norm_num))]
  have hmax_β :
      max (uncertaintyBeta corJ1P₁ corJ1Δ₁) (uncertaintyBeta corJ1P₂ corJ1Δ₂) =
        Real.log (3 / 5) := by
    rw [hβ₁, hβ₂, max_eq_left (Real.log_le_log (by norm_num) (by norm_num))]
  have hmax_δ :
      max (uncertaintyDelta corJ1P₁ corJ1Δ₁) (uncertaintyDelta corJ1P₂ corJ1Δ₂) = 4 / 5 := by
    rw [hδ₁, hδ₂, max_self]
  have hdt1 :
      dependencyTriadCPL (uncertaintyAlpha corJ1P₁ corJ1Δ₁) (uncertaintyBeta corJ1P₁ corJ1Δ₁)
        (uncertaintyDelta corJ1P₁ corJ1Δ₁) (Real.log 3) = Real.log (5 / 2) := by
    rw [hα₁, hβ₁, hδ₁, dependencyTriadCPL_apply, Real.exp_add,
      Real.exp_log (by norm_num), Real.exp_log (by norm_num)]
    split_ifs with h
    · norm_num at h
    · congr 1; norm_num
  have hdt_sup :
      dependencyTriadCPL
        (max (uncertaintyAlpha corJ1P₁ corJ1Δ₁) (uncertaintyAlpha corJ1P₂ corJ1Δ₂))
        (max (uncertaintyBeta corJ1P₁ corJ1Δ₁) (uncertaintyBeta corJ1P₂ corJ1Δ₂))
        (max (uncertaintyDelta corJ1P₁ corJ1Δ₁) (uncertaintyDelta corJ1P₂ corJ1Δ₂))
        (Real.log 3) = Real.log (125 / 53) := by
    rw [hmax_α, hmax_β, hmax_δ, dependencyTriadCPL_apply, Real.exp_add,
      Real.exp_log (by norm_num), Real.exp_log (by norm_num), Real.exp_log (by norm_num)]
    split_ifs with h
    · norm_num at h
    · congr 1; norm_num
  refine ⟨corJ1P₁, corJ1Δ₁, corJ1P₂, corJ1Δ₂, corJ1_hP₁, corJ1_hP₂, hne₁, hne₂,
    hposP₁, corJ1_hposΔ₁, hposP₂, corJ1_hposΔ₂,
    by rw [hα₁]; exact Real.log_pos (by norm_num), by rw [hδ₁raw]; norm_num,
    by rw [hα₂]; exact Real.log_pos (by norm_num), by rw [hδ₂raw]; norm_num,
    by rw [hβ₁]; exact Real.log_neg (by norm_num) (by norm_num),
    by rw [hβ₂]; exact Real.log_neg (by norm_num) (by norm_num), ?_⟩
  rw [hdt_sup, hdt1]
  exact Real.log_lt_log (by norm_num) (by norm_num)

end SourceDiscrepancyCounterexamples

end Papers.arxiv_2608_03737
