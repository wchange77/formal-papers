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

public import Papers.arxiv_2608_03737.DependencyTriad
import Mathlib.Data.Fin.VecNotation

/-!
# Distributional Uncertainty and the Dependency Triad Upper Bound

This module formalizes the distributional uncertainty model, the updated bilinear-fractional CPL
optimization problem, the uncertainty-aware Dependency Triad parameters $(\hat{\alpha}, \hat{\beta},
\hat{\delta})$, and the worst-case privacy upper-bound guarantee from Section 2.3, Section 3.1,
Section 4.3, Section 5.1, and Appendix J of Sandaru Jayawardana, Sennur Ulukus, Ming Ding, and
Kanchana Thilakarathna, *Dependency Triad: A Metric to Quantify the Dependencies Between Attributes
for Local Differential Privacy* (`arXiv:2608.03737v1`):

1. **Entry-wise distributional uncertainty boxes (Section 2.3 & Section 3.1)**: predicates
   `InUncertaintyBox` and `IsMatrixWithinUncertainty`, probability-clamped coordinate intervals
   `boxLower` and `boxUpper`, and subset mass extrema `boxSubsetMaxMass` and `boxSubsetMinMass`.
2. **Uncertainty-aware Dependency Triad parameters (Theorem 4.8 & Definition 5.1)**: raw ratio
   `uncertaintyAlphaRatio`, logarithmic parameter `uncertaintyAlpha`, raw and clamped sparsity
   parameters `uncertaintyDeltaRaw` and `uncertaintyDelta`, exact worst-case subset mass gap
   `uncertaintyPairPhi` and `uncertaintyPhi` (with exact attainment and `sSup` characterizations
   `uncertaintyPairPhi_eq_sSup` and `uncertaintyPhi_eq_sSup`), and calibrated parameter
   `uncertaintyBeta`.
3. **Worst-case CPL upper bound (Theorem 4.8 & Section 3.1)**: automatic denominator negativity
   `uncertainty_limitCalibratedBeta_denom_neg` whenever $\hat{\alpha} > 0$ and
   $\hat{\delta}_{\mathrm{raw}} < 1$, upper-bound theorems
   `pairwiseCPL_le_uncertainty_dependencyTriadCPL_of_ge_phi`,
   `optimalCPL_le_uncertainty_dependencyTriadCPL_of_ge_phi`,
   `pairwiseCPL_le_uncertainty_dependencyTriadCPL`, `optimalCPL_le_uncertainty_dependencyTriadCPL`,
   the saturated branch `optimalCPL_le_eps_of_uncertaintyDelta_eq_one`, the Section 3.1
   bilinear-fractional bound `cplObjective_le_exp_uncertainty_dependencyTriadCPL`, exact
   zero-uncertainty recovery (`uncertaintyDeltaRaw_zero`, `uncertaintyPhi_zero`), and a sparse
   intended-domain witness on `Fin 2 → Fin 3 → ℝ`.

## Main declarations

- `Papers.arxiv_2608_03737.InUncertaintyBox`,
  `Papers.arxiv_2608_03737.IsMatrixWithinUncertainty`,
  `Papers.arxiv_2608_03737.boxLower`,
  `Papers.arxiv_2608_03737.boxUpper`,
  `Papers.arxiv_2608_03737.boxSubsetMaxMass`,
  `Papers.arxiv_2608_03737.boxSubsetMinMass`: uncertainty box predicates and exact simplex-box
  subset mass bounds.
- `Papers.arxiv_2608_03737.uncertaintyAlphaRatio`,
  `Papers.arxiv_2608_03737.uncertaintyAlpha`,
  `Papers.arxiv_2608_03737.uncertaintyPairDelta`,
  `Papers.arxiv_2608_03737.uncertaintyDeltaRaw`,
  `Papers.arxiv_2608_03737.uncertaintyDelta`,
  `Papers.arxiv_2608_03737.uncertaintyPairPhi`,
  `Papers.arxiv_2608_03737.uncertaintyPhi`,
  `Papers.arxiv_2608_03737.uncertaintyBeta`: uncertainty-aware Dependency Triad parameters.
- `Papers.arxiv_2608_03737.uncertaintyPairPhi_eq_sSup`,
  `Papers.arxiv_2608_03737.uncertaintyPhi_eq_sSup`,
  `Papers.arxiv_2608_03737.sum_le_exp_uncertaintyAlpha_mul_sum_add_uncertaintyDeltaRaw`,
  `Papers.arxiv_2608_03737.uncertainty_limitCalibratedBeta_denom_neg`: exact attainment, slack
  inequality, and unconditional denominator negativity for $\hat{\delta}_{\mathrm{raw}} < 1$.
- `Papers.arxiv_2608_03737.pairwiseCPL_le_uncertainty_dependencyTriadCPL_of_ge_phi`,
  `Papers.arxiv_2608_03737.optimalCPL_le_uncertainty_dependencyTriadCPL_of_ge_phi`,
  `Papers.arxiv_2608_03737.pairwiseCPL_le_uncertainty_dependencyTriadCPL`,
  `Papers.arxiv_2608_03737.optimalCPL_le_uncertainty_dependencyTriadCPL`,
  `Papers.arxiv_2608_03737.cplObjective_le_exp_uncertainty_dependencyTriadCPL`,
  `Papers.arxiv_2608_03737.optimalCPL_le_eps_of_uncertaintyDelta_eq_one`,
  `Papers.arxiv_2608_03737.uncertaintyAlpha_zero`,
  `Papers.arxiv_2608_03737.uncertaintyDeltaRaw_zero`,
  `Papers.arxiv_2608_03737.uncertaintyPhi_zero`,
  `Papers.arxiv_2608_03737.exists_nondegenerate_uncertainty_triad_witness`: uncertainty-aware
  Dependency Triad CPL upper bounds, zero-uncertainty recovery, and joint non-vacuity witness.

## Source correspondence

From `arXiv:2608.03737`:

- Section 2.3 (`paper/2-background.tex:105-120`) and Section 3.1
  (`paper/3-motivation.tex:7-19`): `InUncertaintyBox`,
  `IsMatrixWithinUncertainty`, `cplObjective_le_exp_uncertainty_dependencyTriadCPL`.
- Section 4.3 (`paper/4-methodology.tex:272-281`), Section 5.1
  (`paper/5-dependency_budget.tex:12-45`), and Appendix J
  (`main.tex:662-695`):
  `uncertaintyAlphaRatio`, `uncertaintyAlpha`, `uncertaintyPairDelta`, `uncertaintyDeltaRaw`,
  `uncertaintyDelta`, `uncertaintyPairPhi`, `uncertaintyPhi`, `uncertaintyBeta`,
  `uncertaintyPairPhi_eq_sSup`, `uncertaintyPhi_eq_sSup`,
  `uncertainty_limitCalibratedBeta_denom_neg`, `pairwiseCPL_le_uncertainty_dependencyTriadCPL`,
  `optimalCPL_le_uncertainty_dependencyTriadCPL`, `optimalCPL_le_eps_of_uncertaintyDelta_eq_one`.

## Formalization Notes

In `arXiv:2608.03737v1`, Theorem 4.8 (`paper/4-methodology.tex:276`), Definition 5.1
(`paper/5-dependency_budget.tex:15`), and Appendix J (`main.tex:668`) omit `\ln` from the
definition of $\hat{\alpha}$ (present in Algorithm 1 line 12 and Eq. (11)), omit the upper clamp
$\hat{\delta} < 1$ needed for $\hat{\beta}$ to have a positive logarithm argument, and do not
explicitly include the probability-simplex constraints in the inline definition of $\phi$. This
module formalizes the repaired definitions and sharp theorems; compiling counterexamples to the
literal unguarded source formulas are recorded in `UncertaintyAlgorithms.lean` and
`README.md#formalization-notes`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2608_03737

open InformationTheory ProbabilityTheory

/-! ### Entry-Wise Distributional Uncertainty Boxes and Simplex Mass Bounds -/

section UncertaintyBoxes

variable {X_k XHat : Type*}

/-- Entry-wise distributional uncertainty box around a known distribution $G_K$ with uncertainty
vector $\Delta$: $|G_i - G_{K, i}| \le \Delta_i$ for every $i \in \hat{\mathcal{X}}$. -/
@[expose]
def InUncertaintyBox (G_K Δ G : XHat → ℝ) : Prop :=
  ∀ i : XHat, |G i - G_K i| ≤ Δ i

/-- Unfolding formula for `InUncertaintyBox`. -/
lemma inUncertaintyBox_def (G_K Δ G : XHat → ℝ) :
    InUncertaintyBox G_K Δ G = (∀ i : XHat, |G i - G_K i| ≤ Δ i) := rfl

/-- Characterization of `InUncertaintyBox`. -/
@[simp, grind =]
lemma inUncertaintyBox_iff {G_K Δ G : XHat → ℝ} :
    InUncertaintyBox G_K Δ G ↔ ∀ i : XHat, |G i - G_K i| ≤ Δ i := Iff.rfl

/-- Lower box inequality $G_{K, i} - \Delta_i \le G_i$ for `G` in the uncertainty box. -/
lemma InUncertaintyBox.sub_le {G_K Δ G : XHat → ℝ} (h : InUncertaintyBox G_K Δ G) (i : XHat) :
    G_K i - Δ i ≤ G i := by
  have hi := (abs_sub_le_iff.mp (h i)).2
  linarith

/-- Upper box inequality $G_i \le G_{K, i} + \Delta_i$ for `G` in the uncertainty box. -/
lemma InUncertaintyBox.le_add {G_K Δ G : XHat → ℝ} (h : InUncertaintyBox G_K Δ G) (i : XHat) :
    G i ≤ G_K i + Δ i := by
  have hi := (abs_sub_le_iff.mp (h i)).1
  linarith

/-- Characterization of `InUncertaintyBox` via two-sided interval bounds
$G_{K, i} - \Delta_i \le G_i \le G_{K, i} + \Delta_i$. -/
lemma inUncertaintyBox_iff_bounds {G_K Δ G : XHat → ℝ} :
    InUncertaintyBox G_K Δ G ↔ ∀ i : XHat, G_K i - Δ i ≤ G i ∧ G i ≤ G_K i + Δ i := by
  constructor
  · intro h i
    exact ⟨h.sub_le i, h.le_add i⟩
  · intro h i
    rw [abs_sub_le_iff]
    constructor <;> linarith [(h i).1, (h i).2]

/-- A known vector $G_K$ always lies in its own uncertainty box when $\Delta \ge 0$. -/
lemma inUncertaintyBox_self {G_K Δ : XHat → ℝ} (hΔ : ∀ i, 0 ≤ Δ i) :
    InUncertaintyBox G_K Δ G_K := fun i ↦ by
  simpa using hΔ i

/-- Entry-wise distributional uncertainty relation $\Delta \ge |P_A - P_K|$ between an actual
conditional distribution $P_A$ and a known conditional distribution $P_K$. -/
@[expose]
def IsMatrixWithinUncertainty (P_A P_K Δ : X_k → XHat → ℝ) : Prop :=
  ∀ x : X_k, InUncertaintyBox (P_K x) (Δ x) (P_A x)

/-- Unfolding formula for `IsMatrixWithinUncertainty`. -/
lemma isMatrixWithinUncertainty_def (P_A P_K Δ : X_k → XHat → ℝ) :
    IsMatrixWithinUncertainty P_A P_K Δ =
      (∀ x : X_k, InUncertaintyBox (P_K x) (Δ x) (P_A x)) := rfl

/-- Characterization of `IsMatrixWithinUncertainty`. -/
@[simp, grind =]
lemma isMatrixWithinUncertainty_iff {P_A P_K Δ : X_k → XHat → ℝ} :
    IsMatrixWithinUncertainty P_A P_K Δ ↔ ∀ x u, |P_A x u - P_K x u| ≤ Δ x u := Iff.rfl

/-- Probability-clamped coordinate lower bound $L_i = \max(0, G_{K, i} - \Delta_i)$. -/
@[expose]
def boxLower (G_K Δ : XHat → ℝ) (i : XHat) : ℝ :=
  max 0 (G_K i - Δ i)

/-- Unfolding formula for `boxLower`. -/
lemma boxLower_def (G_K Δ : XHat → ℝ) :
    boxLower G_K Δ = fun i ↦ max 0 (G_K i - Δ i) := rfl

/-- Pointwise evaluation formula for `boxLower`. -/
@[simp, grind =]
lemma boxLower_apply (G_K Δ : XHat → ℝ) (i : XHat) :
    boxLower G_K Δ i = max 0 (G_K i - Δ i) := rfl

/-- Probability-clamped coordinate upper bound $U_i = \min(1, G_{K, i} + \Delta_i)$. -/
@[expose]
def boxUpper (G_K Δ : XHat → ℝ) (i : XHat) : ℝ :=
  min 1 (G_K i + Δ i)

/-- Unfolding formula for `boxUpper`. -/
lemma boxUpper_def (G_K Δ : XHat → ℝ) :
    boxUpper G_K Δ = fun i ↦ min 1 (G_K i + Δ i) := rfl

/-- Pointwise evaluation formula for `boxUpper`. -/
@[simp, grind =]
lemma boxUpper_apply (G_K Δ : XHat → ℝ) (i : XHat) :
    boxUpper G_K Δ i = min 1 (G_K i + Δ i) := rfl

/-- Any probability distribution `G` in `InUncertaintyBox G_K Δ` satisfies
`boxLower G_K Δ i ≤ G i` and `G i ≤ boxUpper G_K Δ i` at every coordinate. -/
lemma mem_boxLower_boxUpper [Fintype XHat] {G_K Δ G : XHat → ℝ}
    (hG : IsProbDist G) (hbox : InUncertaintyBox G_K Δ G) (i : XHat) :
    boxLower G_K Δ i ≤ G i ∧ G i ≤ boxUpper G_K Δ i :=
  ⟨max_le (hG.nonneg i) (hbox.sub_le i), le_min (hG.le_one i) (hbox.le_add i)⟩

/-- Exact maximum probability mass $\min(\sum_{i \in S} U_i, 1 - \sum_{i \notin S} L_i)$
attainable on subset $S$ by probability distributions in the uncertainty box around
$(G_K, \Delta)$. -/
@[expose]
noncomputable def boxSubsetMaxMass [Fintype XHat] (G_K Δ : XHat → ℝ) (S : Finset XHat) : ℝ := by
  classical
  exact min (∑ i ∈ S, boxUpper G_K Δ i) (1 - ∑ i ∈ Finset.univ \ S, boxLower G_K Δ i)

/-- Unfolding formula for `boxSubsetMaxMass`. -/
lemma boxSubsetMaxMass_def [Fintype XHat] [DecidableEq XHat] (G_K Δ : XHat → ℝ) (S : Finset XHat) :
    boxSubsetMaxMass G_K Δ S =
      min (∑ i ∈ S, boxUpper G_K Δ i) (1 - ∑ i ∈ Finset.univ \ S, boxLower G_K Δ i) := by
  dsimp [boxSubsetMaxMass]
  congr!

/-- Pointwise evaluation formula for `boxSubsetMaxMass`. -/
@[simp, grind =]
lemma boxSubsetMaxMass_apply [Fintype XHat] [DecidableEq XHat]
    (G_K Δ : XHat → ℝ) (S : Finset XHat) :
    boxSubsetMaxMass G_K Δ S =
      min (∑ i ∈ S, boxUpper G_K Δ i) (1 - ∑ i ∈ Finset.univ \ S, boxLower G_K Δ i) := by
  dsimp [boxSubsetMaxMass]
  congr!

/-- Exact minimum probability mass $\max(\sum_{i \in S} L_i, 1 - \sum_{i \notin S} U_i)$
attainable on subset $S$ by probability distributions in the uncertainty box around
$(G_K, \Delta)$. -/
@[expose]
noncomputable def boxSubsetMinMass [Fintype XHat] (G_K Δ : XHat → ℝ) (S : Finset XHat) : ℝ := by
  classical
  exact max (∑ i ∈ S, boxLower G_K Δ i) (1 - ∑ i ∈ Finset.univ \ S, boxUpper G_K Δ i)

/-- Unfolding formula for `boxSubsetMinMass`. -/
lemma boxSubsetMinMass_def [Fintype XHat] [DecidableEq XHat] (G_K Δ : XHat → ℝ) (S : Finset XHat) :
    boxSubsetMinMass G_K Δ S =
      max (∑ i ∈ S, boxLower G_K Δ i) (1 - ∑ i ∈ Finset.univ \ S, boxUpper G_K Δ i) := by
  dsimp [boxSubsetMinMass]
  congr!

/-- Pointwise evaluation formula for `boxSubsetMinMass`. -/
@[simp, grind =]
lemma boxSubsetMinMass_apply [Fintype XHat] [DecidableEq XHat]
    (G_K Δ : XHat → ℝ) (S : Finset XHat) :
    boxSubsetMinMass G_K Δ S =
      max (∑ i ∈ S, boxLower G_K Δ i) (1 - ∑ i ∈ Finset.univ \ S, boxUpper G_K Δ i) := by
  dsimp [boxSubsetMinMass]
  congr!

/-- Every probability distribution `G` in `InUncertaintyBox G_K Δ` has subset mass at most
`boxSubsetMaxMass G_K Δ S`. -/
lemma sum_le_boxSubsetMaxMass [Fintype XHat] {G_K Δ G : XHat → ℝ}
    (hG : IsProbDist G) (hbox : InUncertaintyBox G_K Δ G) (S : Finset XHat) :
    ∑ i ∈ S, G i ≤ boxSubsetMaxMass G_K Δ S := by
  classical
  rw [boxSubsetMaxMass_apply]
  refine le_min ?_ ?_
  · exact Finset.sum_le_sum fun i _ ↦ (mem_boxLower_boxUpper hG hbox i).2
  · have hsplit := Finset.sum_sdiff (s₁ := S) (s₂ := Finset.univ) (f := G) (Finset.subset_univ S)
    have hlow : ∑ i ∈ Finset.univ \ S, boxLower G_K Δ i ≤ ∑ i ∈ Finset.univ \ S, G i :=
      Finset.sum_le_sum fun i _ ↦ (mem_boxLower_boxUpper hG hbox i).1
    linarith [hG.sum_eq_one]

/-- Every probability distribution `G` in `InUncertaintyBox G_K Δ` has subset mass at least
`boxSubsetMinMass G_K Δ S`. -/
lemma boxSubsetMinMass_le_sum [Fintype XHat] {G_K Δ G : XHat → ℝ}
    (hG : IsProbDist G) (hbox : InUncertaintyBox G_K Δ G) (S : Finset XHat) :
    boxSubsetMinMass G_K Δ S ≤ ∑ i ∈ S, G i := by
  classical
  rw [boxSubsetMinMass_apply]
  refine max_le ?_ ?_
  · exact Finset.sum_le_sum fun i _ ↦ (mem_boxLower_boxUpper hG hbox i).1
  · have hsplit := Finset.sum_sdiff (s₁ := S) (s₂ := Finset.univ) (f := G) (Finset.subset_univ S)
    have hup : ∑ i ∈ Finset.univ \ S, G i ≤ ∑ i ∈ Finset.univ \ S, boxUpper G_K Δ i :=
      Finset.sum_le_sum fun i _ ↦ (mem_boxLower_boxUpper hG hbox i).2
    linarith [hG.sum_eq_one]

private lemma exists_vector_between_with_sum {T : Finset XHat} {l u : XHat → ℝ} {M : ℝ}
    (hlu : ∀ i ∈ T, l i ≤ u i) (hlow : ∑ i ∈ T, l i ≤ M) (hup : M ≤ ∑ i ∈ T, u i) :
    ∃ g : XHat → ℝ, (∀ i ∈ T, l i ≤ g i ∧ g i ≤ u i) ∧ ∑ i ∈ T, g i = M := by
  let D : ℝ := ∑ i ∈ T, (u i - l i)
  have hD_eq : D = (∑ i ∈ T, u i) - ∑ i ∈ T, l i := Finset.sum_sub_distrib u l
  have hD_nonneg : 0 ≤ D := Finset.sum_nonneg fun i hi ↦ sub_nonneg.mpr (hlu i hi)
  rcases hD_nonneg.eq_or_lt with hD0 | hD_pos
  · refine ⟨l, fun i hi ↦ ⟨le_rfl, hlu i hi⟩, ?_⟩
    linarith
  · let t : ℝ := (M - ∑ i ∈ T, l i) / D
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hlow) hD_pos.le
    have ht1 : t ≤ 1 := by
      rw [div_le_one hD_pos]
      linarith
    refine ⟨fun i ↦ l i + t * (u i - l i), fun i hi ↦ ?_, ?_⟩
    · have hdiff : 0 ≤ u i - l i := sub_nonneg.mpr (hlu i hi)
      exact ⟨by linarith [mul_nonneg ht0 hdiff], by nlinarith⟩
    · calc
        ∑ i ∈ T, (l i + t * (u i - l i)) = (∑ i ∈ T, l i) + t * D := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ = M := by
          dsimp only [t]
          rw [div_mul_cancel₀ _ hD_pos.ne']
          ring

private lemma exists_probDist_inBox_with_sum [Fintype XHat] {G_K Δ : XHat → ℝ}
    (hG_K : IsProbDist G_K) (hΔ : ∀ i, 0 ≤ Δ i) (S : Finset XHat) {M : ℝ}
    (hM_low : boxSubsetMinMass G_K Δ S ≤ M) (hM_up : M ≤ boxSubsetMaxMass G_K Δ S) :
    ∃ G : XHat → ℝ, IsProbDist G ∧ InUncertaintyBox G_K Δ G ∧ ∑ i ∈ S, G i = M := by
  classical
  have hself := inUncertaintyBox_self (G_K := G_K) hΔ
  have hlu : ∀ i : XHat, boxLower G_K Δ i ≤ boxUpper G_K Δ i := fun i ↦
    le_trans (mem_boxLower_boxUpper hG_K hself i).1 (mem_boxLower_boxUpper hG_K hself i).2
  rw [boxSubsetMinMass_apply] at hM_low
  rw [boxSubsetMaxMass_apply] at hM_up
  obtain ⟨gS, hgS_bd, hgS_sum⟩ := exists_vector_between_with_sum
    (T := S) (fun i _ ↦ hlu i) (le_trans (le_max_left _ _) hM_low)
    (le_trans hM_up (min_le_left _ _))
  obtain ⟨gC, hgC_bd, hgC_sum⟩ := exists_vector_between_with_sum
    (T := Finset.univ \ S) (M := 1 - M) (fun i _ ↦ hlu i)
    (by linarith [le_trans hM_up (min_le_right _ _)])
    (by linarith [le_trans (le_max_right _ _) hM_low])
  let G : XHat → ℝ := fun i ↦ if i ∈ S then gS i else gC i
  have hG_bd : ∀ i : XHat, boxLower G_K Δ i ≤ G i ∧ G i ≤ boxUpper G_K Δ i := fun i ↦ by
    by_cases hi : i ∈ S
    · simp only [G, hi, ↓reduceIte]
      exact hgS_bd i hi
    · simp only [G, hi, ↓reduceIte]
      exact hgC_bd i (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩)
  have hsumS : ∑ i ∈ S, G i = M := by
    calc
      ∑ i ∈ S, G i = ∑ i ∈ S, gS i := Finset.sum_congr rfl fun i hi ↦ by simp [G, hi]
      _ = M := hgS_sum
  have hsumC : ∑ i ∈ Finset.univ \ S, G i = 1 - M := by
    calc
      ∑ i ∈ Finset.univ \ S, G i = ∑ i ∈ Finset.univ \ S, gC i :=
        Finset.sum_congr rfl fun i hi ↦ by simp [G, (Finset.mem_sdiff.mp hi).2]
      _ = 1 - M := hgC_sum
  have hprob : IsProbDist G := by
    rw [isProbDist_iff]
    refine ⟨fun i ↦ le_trans (le_max_left 0 _) (hG_bd i).1, ?_⟩
    have hsplit := Finset.sum_sdiff (s₁ := S) (s₂ := Finset.univ) (f := G) (Finset.subset_univ S)
    linarith
  have hbox : InUncertaintyBox G_K Δ G := by
    rw [inUncertaintyBox_iff_bounds]
    intro i
    exact ⟨le_trans (le_max_right 0 _) (hG_bd i).1, le_trans (hG_bd i).2 (min_le_right 1 _)⟩
  exact ⟨G, hprob, hbox, hsumS⟩

/-- Exact attainment of `boxSubsetMaxMass` by a probability distribution in the uncertainty box. -/
theorem exists_probDist_sum_eq_boxSubsetMaxMass [Fintype XHat] {G_K Δ : XHat → ℝ}
    (hG_K : IsProbDist G_K) (hΔ : ∀ i, 0 ≤ Δ i) (S : Finset XHat) :
    ∃ G : XHat → ℝ, IsProbDist G ∧ InUncertaintyBox G_K Δ G ∧
      ∑ i ∈ S, G i = boxSubsetMaxMass G_K Δ S := by
  have hself := inUncertaintyBox_self (G_K := G_K) hΔ
  have hle : boxSubsetMinMass G_K Δ S ≤ boxSubsetMaxMass G_K Δ S :=
    le_trans (boxSubsetMinMass_le_sum hG_K hself S) (sum_le_boxSubsetMaxMass hG_K hself S)
  exact exists_probDist_inBox_with_sum hG_K hΔ S hle le_rfl

/-- Exact attainment of `boxSubsetMinMass` by a probability distribution in the uncertainty box. -/
theorem exists_probDist_sum_eq_boxSubsetMinMass [Fintype XHat] {G_K Δ : XHat → ℝ}
    (hG_K : IsProbDist G_K) (hΔ : ∀ i, 0 ≤ Δ i) (S : Finset XHat) :
    ∃ G : XHat → ℝ, IsProbDist G ∧ InUncertaintyBox G_K Δ G ∧
      ∑ i ∈ S, G i = boxSubsetMinMass G_K Δ S := by
  have hself := inUncertaintyBox_self (G_K := G_K) hΔ
  have hle : boxSubsetMinMass G_K Δ S ≤ boxSubsetMaxMass G_K Δ S :=
    le_trans (boxSubsetMinMass_le_sum hG_K hself S) (sum_le_boxSubsetMaxMass hG_K hself S)
  exact exists_probDist_inBox_with_sum hG_K hΔ S le_rfl hle

end UncertaintyBoxes

/-! ### Uncertainty-Aware Dependency Triad Parameters (Theorem 4.8 & Definition 5.1) -/

section UncertaintyTriadParameters

variable {X_k XHat : Type*}

/-- Maximum uncertainty-inflated likelihood ratio
$\max_{x, x' \in \mathcal{X}_k,\, u \in \hat{\mathcal{X}},\, P_K(u \mid x') - \Delta_{x', u} > 0}
\frac{\min(1, P_K(u \mid x) + \Delta_{x, u})}{P_K(u \mid x') - \Delta_{x', u}}$
(the raw ratio expression before taking $\ln$). -/
@[expose]
noncomputable def uncertaintyAlphaRatio [Fintype X_k] [Nonempty X_k]
    [Fintype XHat] [Nonempty XHat] (P_K Δ : X_k → XHat → ℝ) : ℝ := by
  classical
  exact (Finset.univ : Finset (X_k × X_k × XHat)).sup' Finset.univ_nonempty fun p ↦
    if 0 < P_K p.2.1 p.2.2 - Δ p.2.1 p.2.2 then
      min 1 (P_K p.1 p.2.2 + Δ p.1 p.2.2) / (P_K p.2.1 p.2.2 - Δ p.2.1 p.2.2)
    else 0

/-- Unfolding formula for `uncertaintyAlphaRatio`. -/
lemma uncertaintyAlphaRatio_def [Fintype X_k] [Nonempty X_k]
    [Fintype XHat] [Nonempty XHat] (P_K Δ : X_k → XHat → ℝ) :
    uncertaintyAlphaRatio P_K Δ =
      (Finset.univ : Finset (X_k × X_k × XHat)).sup' Finset.univ_nonempty fun p ↦
        @ite _ (0 < P_K p.2.1 p.2.2 - Δ p.2.1 p.2.2) (Classical.dec _)
          (min 1 (P_K p.1 p.2.2 + Δ p.1 p.2.2) / (P_K p.2.1 p.2.2 - Δ p.2.1 p.2.2)) 0 := rfl

/-- Pointwise evaluation formula for `uncertaintyAlphaRatio`. -/
lemma uncertaintyAlphaRatio_apply [Fintype X_k] [Nonempty X_k]
    [Fintype XHat] [Nonempty XHat] (P_K Δ : X_k → XHat → ℝ) :
    uncertaintyAlphaRatio P_K Δ =
      (Finset.univ : Finset (X_k × X_k × XHat)).sup' Finset.univ_nonempty fun p ↦
        @ite _ (0 < P_K p.2.1 p.2.2 - Δ p.2.1 p.2.2) (Classical.dec _)
          (min 1 (P_K p.1 p.2.2 + Δ p.1 p.2.2) / (P_K p.2.1 p.2.2 - Δ p.2.1 p.2.2)) 0 := rfl

/-- Coordinatewise upper bound by `uncertaintyAlphaRatio` at every positive lower-bound triple. -/
lemma ratio_le_uncertaintyAlphaRatio [Fintype X_k] [Nonempty X_k]
    [Fintype XHat] [Nonempty XHat] {P_K Δ : X_k → XHat → ℝ} {x x' : X_k} {u : XHat}
    (hpos : 0 < P_K x' u - Δ x' u) :
    min 1 (P_K x u + Δ x u) / (P_K x' u - Δ x' u) ≤ uncertaintyAlphaRatio P_K Δ := by
  classical
  let f : X_k × X_k × XHat → ℝ := fun p ↦
    @ite _ (0 < P_K p.2.1 p.2.2 - Δ p.2.1 p.2.2) (Classical.dec _)
      (min 1 (P_K p.1 p.2.2 + Δ p.1 p.2.2) / (P_K p.2.1 p.2.2 - Δ p.2.1 p.2.2)) 0
  have hf : f (x, x', u) = min 1 (P_K x u + Δ x u) / (P_K x' u - Δ x' u) := by
    simp only [f, hpos, ↓reduceIte]
  rw [← hf, uncertaintyAlphaRatio_apply]
  exact Finset.le_sup' (f := f) (Finset.mem_univ (x, x', u))

/-- Uncertainty-aware Dependency Triad upper log-ratio parameter
$\hat{\alpha} = \ln \mathrm{uncertaintyAlphaRatio}(P_K, \Delta)$. -/
@[expose]
noncomputable def uncertaintyAlpha [Fintype X_k] [Nonempty X_k]
    [Fintype XHat] [Nonempty XHat] (P_K Δ : X_k → XHat → ℝ) : ℝ :=
  Real.log (uncertaintyAlphaRatio P_K Δ)

/-- Unfolding formula for `uncertaintyAlpha`. -/
lemma uncertaintyAlpha_def [Fintype X_k] [Nonempty X_k]
    [Fintype XHat] [Nonempty XHat] (P_K Δ : X_k → XHat → ℝ) :
    uncertaintyAlpha P_K Δ = Real.log (uncertaintyAlphaRatio P_K Δ) := rfl

/-- Pointwise evaluation formula for `uncertaintyAlpha`. -/
@[simp, grind =]
lemma uncertaintyAlpha_apply [Fintype X_k] [Nonempty X_k]
    [Fintype XHat] [Nonempty XHat] (P_K Δ : X_k → XHat → ℝ) :
    uncertaintyAlpha P_K Δ = Real.log (uncertaintyAlphaRatio P_K Δ) := rfl

/-- Pairwise uncertainty-induced sparsity slack sum
$\overline{\delta}(x, x') = \sum_{u : P_K(u \mid x') - \Delta_{x', u} \le 0}
(P_K(u \mid x) + \Delta_{x, u})$. -/
@[expose]
noncomputable def uncertaintyPairDelta [Fintype XHat]
    (P_K Δ : X_k → XHat → ℝ) (x x' : X_k) : ℝ := by
  classical
  exact ∑ u ∈ Finset.univ.filter (fun u ↦ P_K x' u - Δ x' u ≤ 0), (P_K x u + Δ x u)

/-- Unfolding formula for `uncertaintyPairDelta`. -/
lemma uncertaintyPairDelta_def [Fintype XHat] (P_K Δ : X_k → XHat → ℝ) (x x' : X_k) :
    uncertaintyPairDelta P_K Δ x x' =
      ∑ u ∈ @Finset.filter XHat (fun u ↦ P_K x' u - Δ x' u ≤ 0) (Classical.decPred _) Finset.univ,
        (P_K x u + Δ x u) := rfl

/-- Unclamped maximum sparsity parameter
$\hat{\delta}_{\mathrm{raw}} = \max_{x, x' \in \mathcal{X}_k} \overline{\delta}(x, x')$. -/
@[expose]
noncomputable def uncertaintyDeltaRaw [Fintype X_k] [Nonempty X_k] [Fintype XHat]
    (P_K Δ : X_k → XHat → ℝ) : ℝ :=
  (Finset.univ : Finset (X_k × X_k)).sup' Finset.univ_nonempty
    fun p ↦ uncertaintyPairDelta P_K Δ p.1 p.2

/-- Unfolding formula for `uncertaintyDeltaRaw`. -/
lemma uncertaintyDeltaRaw_def [Fintype X_k] [Nonempty X_k] [Fintype XHat]
    (P_K Δ : X_k → XHat → ℝ) :
    uncertaintyDeltaRaw P_K Δ =
      (Finset.univ : Finset (X_k × X_k)).sup' Finset.univ_nonempty
        fun p ↦ uncertaintyPairDelta P_K Δ p.1 p.2 := rfl

/-- Pointwise evaluation formula for `uncertaintyDeltaRaw`. -/
@[simp, grind =]
lemma uncertaintyDeltaRaw_apply [Fintype X_k] [Nonempty X_k] [Fintype XHat]
    (P_K Δ : X_k → XHat → ℝ) :
    uncertaintyDeltaRaw P_K Δ =
      (Finset.univ : Finset (X_k × X_k)).sup' Finset.univ_nonempty
        fun p ↦ uncertaintyPairDelta P_K Δ p.1 p.2 := rfl

/-- Pairwise upper bound `uncertaintyPairDelta P_K Δ x x' ≤ uncertaintyDeltaRaw P_K Δ`. -/
lemma uncertaintyPairDelta_le_uncertaintyDeltaRaw [Fintype X_k] [Nonempty X_k] [Fintype XHat]
    (P_K Δ : X_k → XHat → ℝ) (x x' : X_k) :
    uncertaintyPairDelta P_K Δ x x' ≤ uncertaintyDeltaRaw P_K Δ :=
  Finset.le_sup' (f := fun p : X_k × X_k ↦ uncertaintyPairDelta P_K Δ p.1 p.2)
    (Finset.mem_univ (x, x'))

/-- Probability-clamped uncertainty sparsity parameter
$\hat{\delta} = \min(1, \hat{\delta}_{\mathrm{raw}}) \in [0, 1]$. -/
@[expose]
noncomputable def uncertaintyDelta [Fintype X_k] [Nonempty X_k] [Fintype XHat]
    (P_K Δ : X_k → XHat → ℝ) : ℝ :=
  min 1 (uncertaintyDeltaRaw P_K Δ)

/-- Unfolding formula for `uncertaintyDelta`. -/
lemma uncertaintyDelta_def [Fintype X_k] [Nonempty X_k] [Fintype XHat]
    (P_K Δ : X_k → XHat → ℝ) :
    uncertaintyDelta P_K Δ = min 1 (uncertaintyDeltaRaw P_K Δ) := rfl

/-- Pointwise evaluation formula for `uncertaintyDelta`. -/
@[simp, grind =]
lemma uncertaintyDelta_apply [Fintype X_k] [Nonempty X_k] [Fintype XHat]
    (P_K Δ : X_k → XHat → ℝ) :
    uncertaintyDelta P_K Δ = min 1 (uncertaintyDeltaRaw P_K Δ) := rfl

/-- Nonnegativity of `uncertaintyDeltaRaw` when $P_K$ is a discrete Markov kernel and
$\Delta \ge 0$. -/
lemma uncertaintyDeltaRaw_nonneg [Fintype X_k] [Nonempty X_k] [Fintype XHat]
    {P_K Δ : X_k → XHat → ℝ} (hP_K : IsDiscreteMarkovKernel P_K) (hΔ : ∀ x u, 0 ≤ Δ x u) :
    0 ≤ uncertaintyDeltaRaw P_K Δ := by
  obtain ⟨x₀⟩ := ‹Nonempty X_k›
  refine le_trans ?_ (uncertaintyPairDelta_le_uncertaintyDeltaRaw P_K Δ x₀ x₀)
  classical
  exact Finset.sum_nonneg fun u _ ↦ add_nonneg ((hP_K x₀).nonneg u) (hΔ x₀ u)

/-- Nonnegativity of `uncertaintyDelta`. -/
lemma uncertaintyDelta_nonneg [Fintype X_k] [Nonempty X_k] [Fintype XHat]
    {P_K Δ : X_k → XHat → ℝ} (hP_K : IsDiscreteMarkovKernel P_K) (hΔ : ∀ x u, 0 ≤ Δ x u) :
    0 ≤ uncertaintyDelta P_K Δ :=
  le_min zero_le_one (uncertaintyDeltaRaw_nonneg hP_K hΔ)

/-- Upper bound `uncertaintyDelta P_K Δ ≤ 1`. -/
lemma uncertaintyDelta_le_one [Fintype X_k] [Nonempty X_k] [Fintype XHat]
    (P_K Δ : X_k → XHat → ℝ) :
    uncertaintyDelta P_K Δ ≤ 1 :=
  min_le_left _ _

/-- Equality `uncertaintyDelta P_K Δ = uncertaintyDeltaRaw P_K Δ` whenever
`uncertaintyDeltaRaw P_K Δ ≤ 1`. -/
lemma uncertaintyDelta_eq_raw [Fintype X_k] [Nonempty X_k] [Fintype XHat]
    {P_K Δ : X_k → XHat → ℝ} (hδ : uncertaintyDeltaRaw P_K Δ ≤ 1) :
    uncertaintyDelta P_K Δ = uncertaintyDeltaRaw P_K Δ :=
  min_eq_right hδ

/-- Exact worst-case subset mass gap $\phi(G_K, \Delta; G'_K, \Delta') =
\max_{S \subseteq \hat{\mathcal{X}}} (\mathrm{boxSubsetMaxMass}(G_K, \Delta, S) -
\mathrm{boxSubsetMinMass}(G'_K, \Delta', S))$ for a pair of uncertainty boxes. -/
@[expose]
noncomputable def uncertaintyPairPhi [Fintype XHat]
    (G_K Δ G'_K Δ' : XHat → ℝ) : ℝ :=
  (Finset.univ : Finset (Finset XHat)).sup' Finset.univ_nonempty
    fun S ↦ boxSubsetMaxMass G_K Δ S - boxSubsetMinMass G'_K Δ' S

/-- Unfolding formula for `uncertaintyPairPhi`. -/
lemma uncertaintyPairPhi_def [Fintype XHat] (G_K Δ G'_K Δ' : XHat → ℝ) :
    uncertaintyPairPhi G_K Δ G'_K Δ' =
      (Finset.univ : Finset (Finset XHat)).sup' Finset.univ_nonempty
        fun S ↦ boxSubsetMaxMass G_K Δ S - boxSubsetMinMass G'_K Δ' S := rfl

/-- Pointwise evaluation formula for `uncertaintyPairPhi`. -/
@[simp, grind =]
lemma uncertaintyPairPhi_apply [Fintype XHat] (G_K Δ G'_K Δ' : XHat → ℝ) :
    uncertaintyPairPhi G_K Δ G'_K Δ' =
      (Finset.univ : Finset (Finset XHat)).sup' Finset.univ_nonempty
        fun S ↦ boxSubsetMaxMass G_K Δ S - boxSubsetMinMass G'_K Δ' S := rfl

/-- Maximum worst-case subset mass gap $\hat{\phi} = \max_{x, x' \in \mathcal{X}_k}
\mathrm{uncertaintyPairPhi}(P_K(x), \Delta(x), P_K(x'), \Delta(x'))$ across all attribute pairs. -/
@[expose]
noncomputable def uncertaintyPhi [Fintype X_k] [Nonempty X_k] [Fintype XHat]
    (P_K Δ : X_k → XHat → ℝ) : ℝ :=
  (Finset.univ : Finset (X_k × X_k)).sup' Finset.univ_nonempty
    fun p ↦ uncertaintyPairPhi (P_K p.1) (Δ p.1) (P_K p.2) (Δ p.2)

/-- Unfolding formula for `uncertaintyPhi`. -/
lemma uncertaintyPhi_def [Fintype X_k] [Nonempty X_k] [Fintype XHat]
    (P_K Δ : X_k → XHat → ℝ) :
    uncertaintyPhi P_K Δ =
      (Finset.univ : Finset (X_k × X_k)).sup' Finset.univ_nonempty
        fun p ↦ uncertaintyPairPhi (P_K p.1) (Δ p.1) (P_K p.2) (Δ p.2) := rfl

/-- Pointwise evaluation formula for `uncertaintyPhi`. -/
@[simp, grind =]
lemma uncertaintyPhi_apply [Fintype X_k] [Nonempty X_k] [Fintype XHat]
    (P_K Δ : X_k → XHat → ℝ) :
    uncertaintyPhi P_K Δ =
      (Finset.univ : Finset (X_k × X_k)).sup' Finset.univ_nonempty
        fun p ↦ uncertaintyPairPhi (P_K p.1) (Δ p.1) (P_K p.2) (Δ p.2) := rfl

/-- Uncertainty-aware Dependency Triad lower-level parameter
$\hat{\beta} = \mathrm{limitCalibratedBeta}(\hat{\alpha}, \hat{\delta}, \hat{\phi})$. -/
@[expose]
noncomputable def uncertaintyBeta [Fintype X_k] [Nonempty X_k]
    [Fintype XHat] [Nonempty XHat] (P_K Δ : X_k → XHat → ℝ) : ℝ :=
  limitCalibratedBeta (uncertaintyAlpha P_K Δ) (uncertaintyDelta P_K Δ) (uncertaintyPhi P_K Δ)

/-- Unfolding formula for `uncertaintyBeta`. -/
lemma uncertaintyBeta_def [Fintype X_k] [Nonempty X_k]
    [Fintype XHat] [Nonempty XHat] (P_K Δ : X_k → XHat → ℝ) :
    uncertaintyBeta P_K Δ =
      limitCalibratedBeta (uncertaintyAlpha P_K Δ) (uncertaintyDelta P_K Δ)
        (uncertaintyPhi P_K Δ) := rfl

/-- Pointwise evaluation formula for `uncertaintyBeta`. -/
@[simp, grind =]
lemma uncertaintyBeta_apply [Fintype X_k] [Nonempty X_k]
    [Fintype XHat] [Nonempty XHat] (P_K Δ : X_k → XHat → ℝ) :
    uncertaintyBeta P_K Δ =
      limitCalibratedBeta (uncertaintyAlpha P_K Δ) (uncertaintyDelta P_K Δ)
        (uncertaintyPhi P_K Δ) := rfl

/-- Every feasible probability pair $(G, G')$ in the uncertainty boxes around $(G_K, \Delta)$ and
$(G'_K, \Delta')$ and every subset $S$ satisfies
$\sum_{i \in S} G_i - \sum_{i \in S} G'_i \le \mathrm{uncertaintyPairPhi}(G_K, \Delta, G'_K,
\Delta')$. -/
lemma sum_sub_le_uncertaintyPairPhi [Fintype XHat] {G_K Δ G'_K Δ' G G' : XHat → ℝ}
    (hG : IsProbDist G) (hG' : IsProbDist G')
    (hboxG : InUncertaintyBox G_K Δ G) (hboxG' : InUncertaintyBox G'_K Δ' G')
    (S : Finset XHat) :
    (∑ i ∈ S, G i) - (∑ i ∈ S, G' i) ≤ uncertaintyPairPhi G_K Δ G'_K Δ' := by
  calc
    (∑ i ∈ S, G i) - (∑ i ∈ S, G' i) ≤
        boxSubsetMaxMass G_K Δ S - boxSubsetMinMass G'_K Δ' S :=
      sub_le_sub (sum_le_boxSubsetMaxMass hG hboxG S) (boxSubsetMinMass_le_sum hG' hboxG' S)
    _ ≤ uncertaintyPairPhi G_K Δ G'_K Δ' :=
      Finset.le_sup' (f := fun T ↦ boxSubsetMaxMass G_K Δ T - boxSubsetMinMass G'_K Δ' T)
        (Finset.mem_univ S)

/-- Nonnegativity of `uncertaintyPairPhi` (attained at $S = \emptyset$ by $(G_K, G'_K)$). -/
lemma uncertaintyPairPhi_nonneg [Fintype XHat] {G_K Δ G'_K Δ' : XHat → ℝ}
    (hG_K : IsProbDist G_K) (hG'_K : IsProbDist G'_K)
    (hΔ : ∀ i, 0 ≤ Δ i) (hΔ' : ∀ i, 0 ≤ Δ' i) :
    0 ≤ uncertaintyPairPhi G_K Δ G'_K Δ' := by
  have h := sum_sub_le_uncertaintyPairPhi hG_K hG'_K (inUncertaintyBox_self hΔ)
    (inUncertaintyBox_self hΔ') ∅
  simpa using h

/-- Nonnegativity of `uncertaintyPhi`. -/
lemma uncertaintyPhi_nonneg [Fintype X_k] [Nonempty X_k] [Fintype XHat]
    {P_K Δ : X_k → XHat → ℝ} (hP_K : IsDiscreteMarkovKernel P_K) (hΔ : ∀ x u, 0 ≤ Δ x u) :
    0 ≤ uncertaintyPhi P_K Δ := by
  obtain ⟨x₀⟩ := ‹Nonempty X_k›
  exact le_trans
    (uncertaintyPairPhi_nonneg (hP_K x₀) (hP_K x₀) (hΔ x₀) (hΔ x₀))
    (Finset.le_sup'
      (f := fun p : X_k × X_k ↦ uncertaintyPairPhi (P_K p.1) (Δ p.1) (P_K p.2) (Δ p.2))
      (Finset.mem_univ (x₀, x₀)))

/-- Exact attainment of `uncertaintyPairPhi` by feasible probability distributions $G, G'$ in the
uncertainty boxes and a subset $S \subseteq \hat{\mathcal{X}}$. -/
theorem exists_attaining_uncertaintyPairPhi [Fintype XHat] {G_K Δ G'_K Δ' : XHat → ℝ}
    (hG_K : IsProbDist G_K) (hG'_K : IsProbDist G'_K)
    (hΔ : ∀ i, 0 ≤ Δ i) (hΔ' : ∀ i, 0 ≤ Δ' i) :
    ∃ (S : Finset XHat) (G G' : XHat → ℝ),
      IsProbDist G ∧ IsProbDist G' ∧
      InUncertaintyBox G_K Δ G ∧ InUncertaintyBox G'_K Δ' G' ∧
      (∑ i ∈ S, G i) - (∑ i ∈ S, G' i) = uncertaintyPairPhi G_K Δ G'_K Δ' := by
  obtain ⟨S, _, hS⟩ :=
    Finset.exists_mem_eq_sup' (s := (Finset.univ : Finset (Finset XHat))) Finset.univ_nonempty
      (fun T ↦ boxSubsetMaxMass G_K Δ T - boxSubsetMinMass G'_K Δ' T)
  obtain ⟨G, hG, hboxG, hsumG⟩ := exists_probDist_sum_eq_boxSubsetMaxMass hG_K hΔ S
  obtain ⟨G', hG', hboxG', hsumG'⟩ := exists_probDist_sum_eq_boxSubsetMinMass hG'_K hΔ' S
  exact ⟨S, G, G', hG, hG', hboxG, hboxG', by rw [hsumG, hsumG', ← hS, uncertaintyPairPhi_apply]⟩

/-- Exact `sSup` characterization of `uncertaintyPairPhi` over all feasible subsets and
probability distributions in the uncertainty boxes. -/
theorem uncertaintyPairPhi_eq_sSup [Fintype XHat] {G_K Δ G'_K Δ' : XHat → ℝ}
    (hG_K : IsProbDist G_K) (hG'_K : IsProbDist G'_K)
    (hΔ : ∀ i, 0 ≤ Δ i) (hΔ' : ∀ i, 0 ≤ Δ' i) :
    uncertaintyPairPhi G_K Δ G'_K Δ' =
      sSup ((fun t : Finset XHat × (XHat → ℝ) × (XHat → ℝ) ↦
          (∑ i ∈ t.1, t.2.1 i) - (∑ i ∈ t.1, t.2.2 i)) ''
        {t | IsProbDist t.2.1 ∧ IsProbDist t.2.2 ∧
          InUncertaintyBox G_K Δ t.2.1 ∧ InUncertaintyBox G'_K Δ' t.2.2}) := by
  obtain ⟨S, G, G', hG, hG', hboxG, hboxG', hatt⟩ :=
    exists_attaining_uncertaintyPairPhi hG_K hG'_K hΔ hΔ'
  apply le_antisymm
  · rw [← hatt]
    refine le_csSup ?_ ⟨(S, G, G'), ⟨hG, hG', hboxG, hboxG'⟩, rfl⟩
    refine ⟨uncertaintyPairPhi G_K Δ G'_K Δ', ?_⟩
    rintro _ ⟨⟨T, P, Q⟩, ⟨hP, hQ, hboxP, hboxQ⟩, rfl⟩
    exact sum_sub_le_uncertaintyPairPhi hP hQ hboxP hboxQ T
  · refine csSup_le ⟨(∑ i ∈ S, G i) - (∑ i ∈ S, G' i),
      ⟨(S, G, G'), ⟨hG, hG', hboxG, hboxG'⟩, rfl⟩⟩ ?_
    rintro _ ⟨⟨T, P, Q⟩, ⟨hP, hQ, hboxP, hboxQ⟩, rfl⟩
    exact sum_sub_le_uncertaintyPairPhi hP hQ hboxP hboxQ T

/-- Exact attainment of `uncertaintyPhi` across all attribute pairs $(x, x')$, subsets $S$, and
feasible probability distributions $(G, G')$ in the uncertainty boxes. -/
theorem exists_attaining_uncertaintyPhi [Fintype X_k] [Nonempty X_k] [Fintype XHat]
    {P_K Δ : X_k → XHat → ℝ}
    (hP_K : IsDiscreteMarkovKernel P_K) (hΔ : ∀ x u, 0 ≤ Δ x u) :
    ∃ (x x' : X_k) (S : Finset XHat) (G G' : XHat → ℝ),
      IsProbDist G ∧ IsProbDist G' ∧
      InUncertaintyBox (P_K x) (Δ x) G ∧ InUncertaintyBox (P_K x') (Δ x') G' ∧
      (∑ i ∈ S, G i) - (∑ i ∈ S, G' i) = uncertaintyPhi P_K Δ := by
  obtain ⟨p, _, hp⟩ :=
    Finset.exists_mem_eq_sup' (s := (Finset.univ : Finset (X_k × X_k))) Finset.univ_nonempty
      (fun q ↦ uncertaintyPairPhi (P_K q.1) (Δ q.1) (P_K q.2) (Δ q.2))
  obtain ⟨S, G, G', hG, hG', hboxG, hboxG', hatt⟩ :=
    exists_attaining_uncertaintyPairPhi (hP_K p.1) (hP_K p.2) (hΔ p.1) (hΔ p.2)
  exact ⟨p.1, p.2, S, G, G', hG, hG', hboxG, hboxG', by rw [hatt, ← hp, uncertaintyPhi_apply]⟩

/-- Exact `sSup` characterization of `uncertaintyPhi` as the supremum of subset mass gaps
$\sum_{i \in S} G_i - \sum_{i \in S} G'_i$ over all pairs $(x, x')$, subsets $S$, and valid
probability distributions $(G, G')$ inside the uncertainty boxes around $(P_K, \Delta)$. -/
theorem uncertaintyPhi_eq_sSup [Fintype X_k] [Nonempty X_k] [Fintype XHat]
    {P_K Δ : X_k → XHat → ℝ}
    (hP_K : IsDiscreteMarkovKernel P_K) (hΔ : ∀ x u, 0 ≤ Δ x u) :
    uncertaintyPhi P_K Δ =
      sSup ((fun t : X_k × X_k × Finset XHat × (XHat → ℝ) × (XHat → ℝ) ↦
          (∑ i ∈ t.2.2.1, t.2.2.2.1 i) - (∑ i ∈ t.2.2.1, t.2.2.2.2 i)) ''
        {t | IsProbDist t.2.2.2.1 ∧ IsProbDist t.2.2.2.2 ∧
          InUncertaintyBox (P_K t.1) (Δ t.1) t.2.2.2.1 ∧
          InUncertaintyBox (P_K t.2.1) (Δ t.2.1) t.2.2.2.2}) := by
  obtain ⟨x, x', S, G, G', hG, hG', hboxG, hboxG', hatt⟩ :=
    exists_attaining_uncertaintyPhi hP_K hΔ
  have hle_all : ∀ t : X_k × X_k × Finset XHat × (XHat → ℝ) × (XHat → ℝ),
      IsProbDist t.2.2.2.1 ∧ IsProbDist t.2.2.2.2 ∧
        InUncertaintyBox (P_K t.1) (Δ t.1) t.2.2.2.1 ∧
        InUncertaintyBox (P_K t.2.1) (Δ t.2.1) t.2.2.2.2 →
      (∑ i ∈ t.2.2.1, t.2.2.2.1 i) - (∑ i ∈ t.2.2.1, t.2.2.2.2 i) ≤ uncertaintyPhi P_K Δ := by
    rintro ⟨y, y', T, P, Q⟩ ⟨hP, hQ, hboxP, hboxQ⟩
    exact le_trans (sum_sub_le_uncertaintyPairPhi hP hQ hboxP hboxQ T)
      (Finset.le_sup'
        (f := fun p : X_k × X_k ↦ uncertaintyPairPhi (P_K p.1) (Δ p.1) (P_K p.2) (Δ p.2))
        (Finset.mem_univ (y, y')))
  apply le_antisymm
  · rw [← hatt]
    refine le_csSup ?_ ⟨(x, x', S, G, G'), ⟨hG, hG', hboxG, hboxG'⟩, rfl⟩
    refine ⟨uncertaintyPhi P_K Δ, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact hle_all t ht
  · refine csSup_le ⟨(∑ i ∈ S, G i) - (∑ i ∈ S, G' i),
      ⟨(x, x', S, G, G'), ⟨hG, hG', hboxG, hboxG'⟩, rfl⟩⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    exact hle_all t ht

end UncertaintyTriadParameters

/-! ### Worst-Case CPL Upper Bound Under Distributional Uncertainty (Theorem 4.8) -/

section UncertaintyUpperBound

variable {X_k XHat : Type*}

/-- Coordinatewise likelihood-ratio inequality inside the uncertainty box at any index with
strictly positive lower bound $P_K(u \mid x') - \Delta_{x', u} > 0$. -/
lemma le_exp_uncertaintyAlpha_mul_of_pos [Fintype X_k] [Nonempty X_k]
    [Fintype XHat] [Nonempty XHat] {P_K Δ : X_k → XHat → ℝ} {x x' : X_k}
    {G G' : XHat → ℝ} (hG : IsProbDist G) (hG' : IsProbDist G')
    (hboxG : InUncertaintyBox (P_K x) (Δ x) G) (hboxG' : InUncertaintyBox (P_K x') (Δ x') G')
    {u : XHat} (hpos : 0 < P_K x' u - Δ x' u) :
    G u ≤ Real.exp (uncertaintyAlpha P_K Δ) * G' u := by
  have hG0 := hG.nonneg u
  rcases hG0.eq_or_lt with hGu0 | hGu_pos
  · rw [← hGu0]
    exact mul_nonneg (Real.exp_pos _).le (hG'.nonneg u)
  · have hmin_pos : 0 < min 1 (P_K x u + Δ x u) :=
      lt_min (lt_of_lt_of_le hGu_pos (hG.le_one u)) (lt_of_lt_of_le hGu_pos (hboxG.le_add u))
    have hratio_pos : 0 < min 1 (P_K x u + Δ x u) / (P_K x' u - Δ x' u) :=
      div_pos hmin_pos hpos
    have hsup_ge := ratio_le_uncertaintyAlphaRatio (P_K := P_K) (Δ := Δ) (x := x) (x' := x')
      (u := u) hpos
    have hsup_pos : 0 < uncertaintyAlphaRatio P_K Δ := lt_of_lt_of_le hratio_pos hsup_ge
    rw [uncertaintyAlpha_apply, Real.exp_log hsup_pos]
    have hGu_le : G u ≤ min 1 (P_K x u + Δ x u) := le_min (hG.le_one u) (hboxG.le_add u)
    have hG'u_ge : P_K x' u - Δ x' u ≤ G' u := hboxG'.sub_le u
    have hG'u_pos : 0 < G' u := lt_of_lt_of_le hpos hG'u_ge
    have hdiv_le : G u / G' u ≤ min 1 (P_K x u + Δ x u) / (P_K x' u - Δ x' u) := by
      calc
        G u / G' u ≤ min 1 (P_K x u + Δ x u) / G' u :=
          div_le_div_of_nonneg_right hGu_le hG'u_pos.le
        _ ≤ min 1 (P_K x u + Δ x u) / (P_K x' u - Δ x' u) :=
          div_le_div_of_nonneg_left hmin_pos.le hpos hG'u_ge
    exact (div_le_iff₀ hG'u_pos).mp (le_trans hdiv_le hsup_ge)

/-- Subset slack inequality $\sum_{u \in S} G_u \le e^{\hat{\alpha}} \sum_{u \in S} G'_u +
\hat{\delta}_{\mathrm{raw}}$ for every feasible probability pair $(G, G')$ in the uncertainty
boxes around $(P_K(x), \Delta(x))$ and $(P_K(x'), \Delta(x'))$. -/
theorem sum_le_exp_uncertaintyAlpha_mul_sum_add_uncertaintyDeltaRaw [Fintype X_k] [Nonempty X_k]
    [Fintype XHat] [Nonempty XHat] {P_K Δ : X_k → XHat → ℝ}
    (hP_K : IsDiscreteMarkovKernel P_K) (hΔ : ∀ x u, 0 ≤ Δ x u)
    {x x' : X_k} {G G' : XHat → ℝ} (hG : IsProbDist G) (hG' : IsProbDist G')
    (hboxG : InUncertaintyBox (P_K x) (Δ x) G) (hboxG' : InUncertaintyBox (P_K x') (Δ x') G')
    (S : Finset XHat) :
    ∑ u ∈ S, G u ≤
      Real.exp (uncertaintyAlpha P_K Δ) * (∑ u ∈ S, G' u) + uncertaintyDeltaRaw P_K Δ := by
  classical
  let slack : XHat → ℝ := fun u ↦ if P_K x' u - Δ x' u ≤ 0 then P_K x u + Δ x u else 0
  have hslack_nonneg : ∀ u : XHat, 0 ≤ slack u := fun u ↦ by
    dsimp only [slack]
    split_ifs
    · exact add_nonneg ((hP_K x).nonneg u) (hΔ x u)
    · exact le_rfl
  have hcoord : ∀ u : XHat, G u ≤ Real.exp (uncertaintyAlpha P_K Δ) * G' u + slack u := fun u ↦ by
    dsimp only [slack]
    by_cases hle : P_K x' u - Δ x' u ≤ 0
    · simp only [hle, ↓reduceIte]
      have h1 : G u ≤ P_K x u + Δ x u := hboxG.le_add u
      have h2 : 0 ≤ Real.exp (uncertaintyAlpha P_K Δ) * G' u :=
        mul_nonneg (Real.exp_pos _).le (hG'.nonneg u)
      linarith
    · simp only [hle, ↓reduceIte, add_zero]
      exact le_exp_uncertaintyAlpha_mul_of_pos hG hG' hboxG hboxG' (not_le.mp hle)
  have hslack_sum : ∑ u : XHat, slack u = uncertaintyPairDelta P_K Δ x x' := by
    rw [uncertaintyPairDelta_def, Finset.sum_filter]
  calc
    ∑ u ∈ S, G u ≤ ∑ u ∈ S, (Real.exp (uncertaintyAlpha P_K Δ) * G' u + slack u) :=
      Finset.sum_le_sum fun u _ ↦ hcoord u
    _ = Real.exp (uncertaintyAlpha P_K Δ) * (∑ u ∈ S, G' u) + ∑ u ∈ S, slack u := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ Real.exp (uncertaintyAlpha P_K Δ) * (∑ u ∈ S, G' u) + ∑ u : XHat, slack u := by
      linarith [Finset.sum_le_univ_sum_of_nonneg (s := S) hslack_nonneg]
    _ = Real.exp (uncertaintyAlpha P_K Δ) * (∑ u ∈ S, G' u) + uncertaintyPairDelta P_K Δ x x' := by
      rw [hslack_sum]
    _ ≤ Real.exp (uncertaintyAlpha P_K Δ) * (∑ u ∈ S, G' u) + uncertaintyDeltaRaw P_K Δ := by
      linarith [uncertaintyPairDelta_le_uncertaintyDeltaRaw P_K Δ x x']

/-- Unconditional strict negativity of the denominator $1 + (-1 + \hat{\phi}) e^{\hat{\alpha}} -
\hat{\delta}$ in `uncertaintyBeta` whenever $\hat{\alpha} > 0$ and
$\hat{\delta}_{\mathrm{raw}} < 1$. -/
theorem uncertainty_limitCalibratedBeta_denom_neg [Fintype X_k] [Nonempty X_k]
    [Fintype XHat] [Nonempty XHat] {P_K Δ : X_k → XHat → ℝ}
    (hP_K : IsDiscreteMarkovKernel P_K) (hΔ : ∀ x u, 0 ≤ Δ x u)
    (hα : 0 < uncertaintyAlpha P_K Δ) (hδ_lt : uncertaintyDeltaRaw P_K Δ < 1) :
    1 + (-1 + uncertaintyPhi P_K Δ) * Real.exp (uncertaintyAlpha P_K Δ) -
        uncertaintyDelta P_K Δ < 0 := by
  classical
  rw [uncertaintyDelta_eq_raw hδ_lt.le]
  obtain ⟨x, x', S, G, G', hG, hG', hboxG, hboxG', hatt⟩ :=
    exists_attaining_uncertaintyPhi hP_K hΔ
  rw [← hatt]
  have hupper := sum_le_exp_uncertaintyAlpha_mul_sum_add_uncertaintyDeltaRaw hP_K hΔ hG hG'
    hboxG hboxG' S
  have hA_le : ∑ u ∈ S, G u ≤ 1 := hG.sum_finset_le_one S
  rcases hA_le.eq_or_lt with hA1 | hA_lt
  · have hcompl_zero : ∑ u ∈ Finset.univ \ S, G u = 0 := by
      have hsplit := Finset.sum_sdiff (s₁ := S) (s₂ := Finset.univ) (f := G) (Finset.subset_univ S)
      linarith [hG.sum_eq_one]
    have hG_zero : ∀ u ∈ Finset.univ \ S, G u = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦ hG.nonneg u).mp hcompl_zero
    have hsub_filter :
        Finset.univ \ S ⊆ Finset.univ.filter (fun u : XHat ↦ P_K x u - Δ x u ≤ 0) := by
      intro u hu
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ u, ?_⟩
      linarith [hboxG.sub_le u, hG_zero u hu]
    have hcompl_G'_le : ∑ u ∈ Finset.univ \ S, G' u ≤ uncertaintyDeltaRaw P_K Δ := by
      calc
        ∑ u ∈ Finset.univ \ S, G' u ≤ ∑ u ∈ Finset.univ \ S, (P_K x' u + Δ x' u) :=
          Finset.sum_le_sum fun u _ ↦ hboxG'.le_add u
        _ ≤ ∑ u ∈ Finset.univ.filter (fun u : XHat ↦ P_K x u - Δ x u ≤ 0), (P_K x' u + Δ x' u) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_filter
            fun u _ _ ↦ add_nonneg ((hP_K x').nonneg u) (hΔ x' u)
        _ = uncertaintyPairDelta P_K Δ x' x := by rw [uncertaintyPairDelta_def]
        _ ≤ uncertaintyDeltaRaw P_K Δ := uncertaintyPairDelta_le_uncertaintyDeltaRaw P_K Δ x' x
    have hB_ge : 1 - uncertaintyDeltaRaw P_K Δ ≤ ∑ u ∈ S, G' u := by
      have hsplit := Finset.sum_sdiff (s₁ := S) (s₂ := Finset.univ) (f := G') (Finset.subset_univ S)
      linarith [hG'.sum_eq_one]
    have hexp_pos : 0 < Real.exp (uncertaintyAlpha P_K Δ) - 1 :=
      sub_pos.mpr (Real.one_lt_exp_iff.mpr hα)
    have h1δ_pos : 0 < 1 - uncertaintyDeltaRaw P_K Δ := sub_pos.mpr hδ_lt
    have hid :
        -(1 + (-1 + ((∑ u ∈ S, G u) - (∑ u ∈ S, G' u))) * Real.exp (uncertaintyAlpha P_K Δ) -
            uncertaintyDeltaRaw P_K Δ) =
          Real.exp (uncertaintyAlpha P_K Δ) * (∑ u ∈ S, G' u) + uncertaintyDeltaRaw P_K Δ - 1 := by
      rw [hA1]
      ring
    have hpos_rhs :
        0 < Real.exp (uncertaintyAlpha P_K Δ) * (∑ u ∈ S, G' u) +
            uncertaintyDeltaRaw P_K Δ - 1 := by
      have hmul :
          Real.exp (uncertaintyAlpha P_K Δ) * (1 - uncertaintyDeltaRaw P_K Δ) ≤
            Real.exp (uncertaintyAlpha P_K Δ) * (∑ u ∈ S, G' u) :=
        mul_le_mul_of_nonneg_left hB_ge (Real.exp_pos _).le
      have hprod : 0 < (Real.exp (uncertaintyAlpha P_K Δ) - 1) * (1 - uncertaintyDeltaRaw P_K Δ) :=
        mul_pos hexp_pos h1δ_pos
      linarith
    linarith
  · exact limitCalibratedBeta_denom_neg hα hA_lt hupper

/-- Pairwise uncertainty-aware Dependency Triad upper bound for any valid upper bound
$\varphi \ge \hat{\phi}$ satisfying the logarithm-domain condition
$1 + (-1 + \varphi) e^{\hat{\alpha}} - \hat{\delta} < 0$. -/
theorem pairwiseCPL_le_uncertainty_dependencyTriadCPL_of_ge_phi [Fintype X_k] [Nonempty X_k]
    [Fintype XHat] [Nonempty XHat] {P_K Δ : X_k → XHat → ℝ} {x x' : X_k}
    {G G' : XHat → ℝ} {φ ε : ℝ}
    (hP_K : IsDiscreteMarkovKernel P_K) (hΔ : ∀ y u, 0 ≤ Δ y u)
    (hG : IsProbDist G) (hG' : IsProbDist G')
    (hboxG : InUncertaintyBox (P_K x) (Δ x) G) (hboxG' : InUncertaintyBox (P_K x') (Δ x') G')
    (hα : 0 < uncertaintyAlpha P_K Δ) (hδ_lt : uncertaintyDeltaRaw P_K Δ < 1)
    (hφ_ge : uncertaintyPhi P_K Δ ≤ φ)
    (hden : 1 + (-1 + φ) * Real.exp (uncertaintyAlpha P_K Δ) - uncertaintyDelta P_K Δ < 0)
    (hε : 0 ≤ ε) :
    pairwiseCPL G G' ε ≤
      dependencyTriadCPL (uncertaintyAlpha P_K Δ)
        (limitCalibratedBeta (uncertaintyAlpha P_K Δ) (uncertaintyDelta P_K Δ) φ)
        (uncertaintyDelta P_K Δ) ε := by
  have hδ_eq := uncertaintyDelta_eq_raw hδ_lt.le
  have hδ1 : uncertaintyDelta P_K Δ < 1 := by rwa [hδ_eq]
  have hφ0 : 0 ≤ φ := le_trans (uncertaintyPhi_nonneg hP_K hΔ) hφ_ge
  refine pairwiseCPL_le_limit_dependencyTriadCPL hG hG' hα hδ1 hφ0 hden ?_ ?_ hε
  · intro S
    rw [hδ_eq]
    exact sum_le_exp_uncertaintyAlpha_mul_sum_add_uncertaintyDeltaRaw hP_K hΔ hG hG' hboxG hboxG' S
  · intro S
    have hpair := sum_sub_le_uncertaintyPairPhi hG hG' hboxG hboxG' S
    have hmat :
        uncertaintyPairPhi (P_K x) (Δ x) (P_K x') (Δ x') ≤ uncertaintyPhi P_K Δ :=
      Finset.le_sup'
        (f := fun p : X_k × X_k ↦ uncertaintyPairPhi (P_K p.1) (Δ p.1) (P_K p.2) (Δ p.2))
        (Finset.mem_univ (x, x'))
    exact le_trans (le_trans hpair hmat) hφ_ge

/-- Matrix-level uncertainty-aware Dependency Triad upper bound for any valid upper bound
$\varphi \ge \hat{\phi}$ satisfying $1 + (-1 + \varphi) e^{\hat{\alpha}} - \hat{\delta} < 0$. -/
theorem optimalCPL_le_uncertainty_dependencyTriadCPL_of_ge_phi [Fintype X_k] [Nonempty X_k]
    [Fintype XHat] [Nonempty XHat] {P_A P_K Δ : X_k → XHat → ℝ} {φ ε : ℝ}
    (hP_A : IsDiscreteMarkovKernel P_A) (hP_K : IsDiscreteMarkovKernel P_K)
    (hΔ : ∀ x u, 0 ≤ Δ x u) (hmat : IsMatrixWithinUncertainty P_A P_K Δ)
    (hα : 0 < uncertaintyAlpha P_K Δ) (hδ_lt : uncertaintyDeltaRaw P_K Δ < 1)
    (hφ_ge : uncertaintyPhi P_K Δ ≤ φ)
    (hden : 1 + (-1 + φ) * Real.exp (uncertaintyAlpha P_K Δ) - uncertaintyDelta P_K Δ < 0)
    (hε : 0 ≤ ε) :
    optimalCPL P_A ε ≤
      dependencyTriadCPL (uncertaintyAlpha P_K Δ)
        (limitCalibratedBeta (uncertaintyAlpha P_K Δ) (uncertaintyDelta P_K Δ) φ)
        (uncertaintyDelta P_K Δ) ε := by
  rw [optimalCPL_apply]
  refine Finset.sup'_le Finset.univ_nonempty _ fun p _ ↦ ?_
  exact pairwiseCPL_le_uncertainty_dependencyTriadCPL_of_ge_phi hP_K hΔ (hP_A p.1) (hP_A p.2)
    (hmat p.1) (hmat p.2) hα hδ_lt hφ_ge hden hε

/-- Pairwise uncertainty-aware Dependency Triad upper bound using the exact parameters
$(\hat{\alpha}, \hat{\beta}, \hat{\delta})$: no separate denominator hypothesis is needed once
$\hat{\alpha} > 0$ and $\hat{\delta}_{\mathrm{raw}} < 1$. -/
theorem pairwiseCPL_le_uncertainty_dependencyTriadCPL [Fintype X_k] [Nonempty X_k]
    [Fintype XHat] [Nonempty XHat] {P_K Δ : X_k → XHat → ℝ} {x x' : X_k}
    {G G' : XHat → ℝ} {ε : ℝ}
    (hP_K : IsDiscreteMarkovKernel P_K) (hΔ : ∀ y u, 0 ≤ Δ y u)
    (hG : IsProbDist G) (hG' : IsProbDist G')
    (hboxG : InUncertaintyBox (P_K x) (Δ x) G) (hboxG' : InUncertaintyBox (P_K x') (Δ x') G')
    (hα : 0 < uncertaintyAlpha P_K Δ) (hδ_lt : uncertaintyDeltaRaw P_K Δ < 1)
    (hε : 0 ≤ ε) :
    pairwiseCPL G G' ε ≤
      dependencyTriadCPL (uncertaintyAlpha P_K Δ) (uncertaintyBeta P_K Δ)
        (uncertaintyDelta P_K Δ) ε :=
  pairwiseCPL_le_uncertainty_dependencyTriadCPL_of_ge_phi hP_K hΔ hG hG' hboxG hboxG' hα hδ_lt
    le_rfl (uncertainty_limitCalibratedBeta_denom_neg hP_K hΔ hα hδ_lt) hε

/-- Uncertainty-aware Dependency Triad privacy guarantee: for every actual conditional distribution
$P_A$ within entry-wise uncertainty $\Delta$ of $P_K$ and every privacy budget $\varepsilon \ge 0$,
when $\hat{\alpha} > 0$ and $\hat{\delta}_{\mathrm{raw}} < 1$, the exact Dependency Triad
$(\hat{\alpha}, \hat{\beta}, \hat{\delta})$ upper-bounds $\mathrm{CPL}^\star(P_A, \varepsilon)$. -/
theorem optimalCPL_le_uncertainty_dependencyTriadCPL [Fintype X_k] [Nonempty X_k]
    [Fintype XHat] [Nonempty XHat] {P_A P_K Δ : X_k → XHat → ℝ} {ε : ℝ}
    (hP_A : IsDiscreteMarkovKernel P_A) (hP_K : IsDiscreteMarkovKernel P_K)
    (hΔ : ∀ x u, 0 ≤ Δ x u) (hmat : IsMatrixWithinUncertainty P_A P_K Δ)
    (hα : 0 < uncertaintyAlpha P_K Δ) (hδ_lt : uncertaintyDeltaRaw P_K Δ < 1)
    (hε : 0 ≤ ε) :
    optimalCPL P_A ε ≤
      dependencyTriadCPL (uncertaintyAlpha P_K Δ) (uncertaintyBeta P_K Δ)
        (uncertaintyDelta P_K Δ) ε :=
  optimalCPL_le_uncertainty_dependencyTriadCPL_of_ge_phi hP_A hP_K hΔ hmat hα hδ_lt le_rfl
    (uncertainty_limitCalibratedBeta_denom_neg hP_K hΔ hα hδ_lt) hε

/-- Upper bound on the worst-case bilinear-fractional CPL objective $F(S, G, G', \varepsilon)$
for every subset $S$ and feasible probability distributions $(G, G')$ inside the uncertainty boxes
around $(P_K, \Delta)$. -/
theorem cplObjective_le_exp_uncertainty_dependencyTriadCPL [Fintype X_k] [Nonempty X_k]
    [Fintype XHat] [Nonempty XHat] {P_K Δ : X_k → XHat → ℝ} {x x' : X_k}
    {G G' : XHat → ℝ} {ε : ℝ}
    (hP_K : IsDiscreteMarkovKernel P_K) (hΔ : ∀ y u, 0 ≤ Δ y u)
    (hG : IsProbDist G) (hG' : IsProbDist G')
    (hboxG : InUncertaintyBox (P_K x) (Δ x) G) (hboxG' : InUncertaintyBox (P_K x') (Δ x') G')
    (hα : 0 < uncertaintyAlpha P_K Δ) (hδ_lt : uncertaintyDeltaRaw P_K Δ < 1)
    (hε : 0 ≤ ε) (S : Finset XHat) :
    cplObjective S G G' ε ≤
      Real.exp (dependencyTriadCPL (uncertaintyAlpha P_K Δ) (uncertaintyBeta P_K Δ)
        (uncertaintyDelta P_K Δ) ε) := by
  have hle := pairwiseCPL_le_uncertainty_dependencyTriadCPL hP_K hΔ hG hG' hboxG hboxG' hα hδ_lt hε
  calc
    cplObjective S G G' ε ≤ maxCplObjective G G' ε := le_maxCplObjective S G G' ε
    _ = Real.exp (pairwiseCPL G G' ε) :=
      (Real.exp_log (maxCplObjective_pos hG hG' ε)).symm
    _ ≤ Real.exp (dependencyTriadCPL (uncertaintyAlpha P_K Δ) (uncertaintyBeta P_K Δ)
          (uncertaintyDelta P_K Δ) ε) :=
      Real.exp_le_exp.mpr hle

/-- Saturated regime $\hat{\delta}_{\mathrm{raw}} \ge 1$ (where clamped $\hat{\delta} = 1$):
the first-branch formula $\ln(1 + \hat{\delta}(e^\varepsilon - 1)) = \varepsilon$ directly
upper-bounds $\mathrm{CPL}^\star(P_A, \varepsilon)$ for every $\varepsilon \ge 0$. -/
theorem optimalCPL_le_eps_of_uncertaintyDelta_eq_one [Fintype X_k] [Nonempty X_k] [Fintype XHat]
    {P_A P_K Δ : X_k → XHat → ℝ} {ε : ℝ}
    (hP_A : IsDiscreteMarkovKernel P_A)
    (hδ_ge : 1 ≤ uncertaintyDeltaRaw P_K Δ) (hε : 0 ≤ ε) :
    optimalCPL P_A ε ≤ Real.log (1 + uncertaintyDelta P_K Δ * (Real.exp ε - 1)) := by
  have hδ1 : uncertaintyDelta P_K Δ = 1 := min_eq_left hδ_ge
  rw [hδ1]
  have hlog : Real.log (1 + 1 * (Real.exp ε - 1)) = ε := by
    have harg : 1 + 1 * (Real.exp ε - 1) = Real.exp ε := by ring
    rw [harg, Real.log_exp]
  rw [hlog]
  exact optimalCPL_le_eps hP_A hε

/-- Exact zero-uncertainty recovery of $\hat{\alpha}$: when $\Delta \equiv 0$,
`uncertaintyAlpha P_K 0` equals the maximum of `sparseAlphaParam (P_K x) (P_K x')` over all
$(x, x') \in \mathcal{X}_k^2$. -/
theorem uncertaintyAlpha_zero [Fintype X_k] [Nonempty X_k] [Fintype XHat] [Nonempty XHat]
    {P_K : X_k → XHat → ℝ} (hP_K : IsDiscreteMarkovKernel P_K) :
    uncertaintyAlpha P_K (fun _ _ ↦ 0) =
      (Finset.univ : Finset (X_k × X_k)).sup' Finset.univ_nonempty
        fun p ↦ sparseAlphaParam (P_K p.1) (P_K p.2) := by
  have hterm : ∀ x x' : X_k, ∀ u : XHat,
      (if 0 < P_K x' u - 0 then min 1 (P_K x u + 0) / (P_K x' u - 0) else 0) =
        P_K x u / P_K x' u := by
    intro x x' u
    simp only [sub_zero, add_zero, min_eq_right ((hP_K x).le_one u)]
    split_ifs with h
    · rfl
    · have h0 : P_K x' u = 0 := le_antisymm (not_lt.mp h) ((hP_K x').nonneg u)
      simp [h0]
  have hratio_eq : uncertaintyAlphaRatio P_K (fun _ _ ↦ 0) =
      (Finset.univ : Finset (X_k × X_k)).sup' Finset.univ_nonempty
        fun p ↦ (Finset.univ : Finset XHat).sup' Finset.univ_nonempty
          fun u ↦ P_K p.1 u / P_K p.2 u := by
    rw [uncertaintyAlphaRatio_apply]
    apply le_antisymm
    · refine Finset.sup'_le Finset.univ_nonempty _ fun ⟨x, x', u⟩ _ ↦ ?_
      rw [hterm x x' u]
      exact le_trans
        (Finset.le_sup' (f := fun v : XHat ↦ P_K x v / P_K x' v) (Finset.mem_univ u))
        (Finset.le_sup' (f := fun p : X_k × X_k ↦
          (Finset.univ : Finset XHat).sup' Finset.univ_nonempty fun v ↦ P_K p.1 v / P_K p.2 v)
          (Finset.mem_univ (x, x')))
    · refine Finset.sup'_le Finset.univ_nonempty _ fun ⟨x, x'⟩ _ ↦ ?_
      refine Finset.sup'_le Finset.univ_nonempty _ fun u _ ↦ ?_
      rw [← hterm x x' u]
      exact Finset.le_sup' (f := fun p : X_k × X_k × XHat ↦
        if 0 < P_K p.2.1 p.2.2 - 0 then min 1 (P_K p.1 p.2.2 + 0) / (P_K p.2.1 p.2.2 - 0) else 0)
        (Finset.mem_univ (x, x', u))
  have hdiag_ge : ∀ x : X_k,
      1 ≤ (Finset.univ : Finset XHat).sup' Finset.univ_nonempty fun u ↦ P_K x u / P_K x u := by
    intro x
    have hsum1 : ∑ u : XHat, P_K x u = 1 := (hP_K x).sum_eq_one
    have hex : ∃ u : XHat, 0 < P_K x u := by
      by_contra hno
      push Not at hno
      have hle0 : ∑ u : XHat, P_K x u ≤ 0 := Finset.sum_nonpos fun u _ ↦ hno u
      linarith
    obtain ⟨u₀, hu₀⟩ := hex
    have hdiv : P_K x u₀ / P_K x u₀ = 1 := div_self hu₀.ne'
    exact hdiv ▸ Finset.le_sup' (f := fun u : XHat ↦ P_K x u / P_K x u) (Finset.mem_univ u₀)
  obtain ⟨x₀⟩ := ‹Nonempty X_k›
  have hsup_ge : 1 ≤ uncertaintyAlphaRatio P_K (fun _ _ ↦ 0) := by
    rw [hratio_eq]
    exact le_trans (hdiag_ge x₀)
      (Finset.le_sup' (f := fun p : X_k × X_k ↦
        (Finset.univ : Finset XHat).sup' Finset.univ_nonempty fun u ↦ P_K p.1 u / P_K p.2 u)
        (Finset.mem_univ (x₀, x₀)))
  rw [uncertaintyAlpha_apply]
  apply le_antisymm
  · rw [hratio_eq]
    obtain ⟨p, _, hp⟩ := Finset.exists_mem_eq_sup' (s := (Finset.univ : Finset (X_k × X_k)))
      Finset.univ_nonempty
      (fun q ↦ (Finset.univ : Finset XHat).sup' Finset.univ_nonempty fun u ↦ P_K q.1 u / P_K q.2 u)
    rw [hp]
    have hpos_p : 0 < (Finset.univ : Finset XHat).sup' Finset.univ_nonempty
        fun u ↦ P_K p.1 u / P_K p.2 u := by
      have hge1 := hsup_ge
      rw [hratio_eq, hp] at hge1
      linarith
    rw [← sparseAlphaParam_apply]
    exact Finset.le_sup' (f := fun q : X_k × X_k ↦ sparseAlphaParam (P_K q.1) (P_K q.2))
      (Finset.mem_univ p)
  · refine Finset.sup'_le Finset.univ_nonempty _ fun ⟨x, x'⟩ _ ↦ ?_
    rw [sparseAlphaParam_apply]
    have hpair_le :
        (Finset.univ : Finset XHat).sup' Finset.univ_nonempty (fun u ↦ P_K x u / P_K x' u) ≤
          uncertaintyAlphaRatio P_K (fun _ _ ↦ 0) := by
      rw [hratio_eq]
      exact Finset.le_sup' (f := fun q : X_k × X_k ↦
        (Finset.univ : Finset XHat).sup' Finset.univ_nonempty fun u ↦ P_K q.1 u / P_K q.2 u)
        (Finset.mem_univ (x, x'))
    have hpair_nonneg :
        0 ≤ (Finset.univ : Finset XHat).sup' Finset.univ_nonempty fun u ↦ P_K x u / P_K x' u := by
      obtain ⟨u₀⟩ := ‹Nonempty XHat›
      exact le_trans (div_nonneg ((hP_K x).nonneg u₀) ((hP_K x').nonneg u₀))
        (Finset.le_sup' (f := fun u : XHat ↦ P_K x u / P_K x' u) (Finset.mem_univ u₀))
    rcases hpair_nonneg.eq_or_lt with h0 | hpos
    · rw [← h0, Real.log_zero]
      exact Real.log_nonneg hsup_ge
    · exact Real.log_le_log hpos hpair_le

/-- Exact zero-uncertainty recovery of $\hat{\delta}_{\mathrm{raw}}$: when $\Delta \equiv 0$,
`uncertaintyDeltaRaw P_K 0` equals the maximum of `sparseDeltaParam (P_K x) (P_K x')` over all
$(x, x') \in \mathcal{X}_k^2$. -/
theorem uncertaintyDeltaRaw_zero [Fintype X_k] [Nonempty X_k] [Fintype XHat]
    {P_K : X_k → XHat → ℝ} (hP_K : IsDiscreteMarkovKernel P_K) :
    uncertaintyDeltaRaw P_K (fun _ _ ↦ 0) =
      (Finset.univ : Finset (X_k × X_k)).sup' Finset.univ_nonempty
        fun p ↦ sparseDeltaParam (P_K p.1) (P_K p.2) := by
  classical
  have hpair : ∀ x x' : X_k,
      uncertaintyPairDelta P_K (fun _ _ ↦ 0) x x' =
        ∑ u : XHat, tildeDeltaVec (P_K x) (P_K x') u := by
    intro x x'
    rw [uncertaintyPairDelta_def, Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hnn := (hP_K x').nonneg u
    have hiff : P_K x' u - 0 ≤ 0 ↔ P_K x' u = 0 := by
      rw [sub_zero]
      exact ⟨fun h ↦ le_antisymm h hnn, fun h ↦ h.le⟩
    simp only [tildeDeltaVec_apply, add_zero, hiff]
  apply le_antisymm
  · refine Finset.sup'_le Finset.univ_nonempty _ fun p _ ↦ ?_
    rw [hpair p.1 p.2]
    exact le_trans (le_max_left _ _)
      (Finset.le_sup' (f := fun q : X_k × X_k ↦ sparseDeltaParam (P_K q.1) (P_K q.2))
        (Finset.mem_univ p))
  · refine Finset.sup'_le Finset.univ_nonempty _ fun p _ ↦ ?_
    rw [sparseDeltaParam_apply]
    refine max_le ?_ ?_
    · rw [← hpair p.1 p.2]
      exact uncertaintyPairDelta_le_uncertaintyDeltaRaw P_K (fun _ _ ↦ 0) p.1 p.2
    · have hswap :
          ∑ u : XHat, hatDeltaVec (P_K p.1) (P_K p.2) u =
            uncertaintyPairDelta P_K (fun _ _ ↦ 0) p.2 p.1 := by
        rw [hpair p.2 p.1]
        rfl
      rw [hswap]
      exact uncertaintyPairDelta_le_uncertaintyDeltaRaw P_K (fun _ _ ↦ 0) p.2 p.1

/-- Exact zero-uncertainty recovery of $\hat{\phi}$: when $\Delta \equiv 0$,
`uncertaintyPhi P_K 0` equals the maximum positive-excess gap
$\max_{x, x' \in \mathcal{X}_k} (\tilde{A}_{x, x'} - \tilde{B}_{x, x'})$. -/
theorem uncertaintyPhi_zero [Fintype X_k] [Nonempty X_k] [Fintype XHat]
    {P_K : X_k → XHat → ℝ} (hP_K : IsDiscreteMarkovKernel P_K) :
    uncertaintyPhi P_K (fun _ _ ↦ 0) =
      (Finset.univ : Finset (X_k × X_k)).sup' Finset.univ_nonempty
        fun p ↦ posExcessSumA (P_K p.1) (P_K p.2) - posExcessSumB (P_K p.1) (P_K p.2) := by
  have hpair : ∀ x x' : X_k,
      uncertaintyPairPhi (P_K x) (fun _ ↦ 0) (P_K x') (fun _ ↦ 0) =
        posExcessSumA (P_K x) (P_K x') - posExcessSumB (P_K x) (P_K x') := by
    intro x x'
    have h0 : ∀ u : XHat, (0 : ℝ) ≤ 0 := fun _ ↦ le_rfl
    apply le_antisymm
    · obtain ⟨S, G, G', _, _, hboxG, hboxG', hatt⟩ :=
        exists_attaining_uncertaintyPairPhi (hP_K x) (hP_K x') h0 h0
      have hGeq : G = P_K x := funext fun u ↦ sub_eq_zero.mp (abs_nonpos_iff.mp (hboxG u))
      have hG'eq : G' = P_K x' := funext fun u ↦ sub_eq_zero.mp (abs_nonpos_iff.mp (hboxG' u))
      rw [← hatt, hGeq, hG'eq]
      exact sum_sub_le_posExcess_sub (P_K x) (P_K x') S
    · rw [posExcessSumA_apply, posExcessSumB_apply]
      exact sum_sub_le_uncertaintyPairPhi (hP_K x) (hP_K x') (inUncertaintyBox_self h0)
        (inUncertaintyBox_self h0) (posExcessSet (P_K x) (P_K x'))
  rw [uncertaintyPhi_apply]
  exact Finset.sup'_congr Finset.univ_nonempty rfl fun p _ ↦ hpair p.1 p.2

/-- Joint intended-domain non-vacuity witness for the uncertainty-aware Dependency Triad bound on
`Fin 2 → Fin 3 → ℝ`: for known conditional distribution
$P_K = ((1/4, 1/2, 1/4), (1/10, 3/10, 3/5))$, actual distribution
$P_A = ((3/10, 9/20, 1/4), (1/20, 7/20, 3/5)) \ne P_K$, and positive uncertainty $\Delta \equiv
1/10$, all hypotheses of `optimalCPL_le_uncertainty_dependencyTriadCPL` hold simultaneously with
$0 < \hat{\alpha}$, $0 < \hat{\delta} < 1$, and
$\mathrm{CPL}^\star(P_A, \varepsilon) \le \mathrm{dependencyTriadCPL}(\hat{\alpha}, \hat{\beta},
\hat{\delta}, \varepsilon)$ for every $\varepsilon \ge 0$. -/
theorem exists_nondegenerate_uncertainty_triad_witness :
    ∃ (P_A P_K Δ : Fin 2 → Fin 3 → ℝ),
      IsDiscreteMarkovKernel P_A ∧ IsDiscreteMarkovKernel P_K ∧
      P_A ≠ P_K ∧ (∀ x u, 0 < Δ x u) ∧
      IsMatrixWithinUncertainty P_A P_K Δ ∧
      0 < uncertaintyAlpha P_K Δ ∧
      0 < uncertaintyDeltaRaw P_K Δ ∧ uncertaintyDeltaRaw P_K Δ < 1 ∧
      ∀ ε, 0 ≤ ε →
        optimalCPL P_A ε ≤
          dependencyTriadCPL (uncertaintyAlpha P_K Δ) (uncertaintyBeta P_K Δ)
            (uncertaintyDelta P_K Δ) ε := by
  let P_K : Fin 2 → Fin 3 → ℝ :=
    fun x ↦ if x = 0 then ![1 / 4, 1 / 2, 1 / 4] else ![1 / 10, 3 / 10, 3 / 5]
  let P_A : Fin 2 → Fin 3 → ℝ :=
    fun x ↦ if x = 0 then ![3 / 10, 9 / 20, 1 / 4] else ![1 / 20, 7 / 20, 3 / 5]
  let Δ : Fin 2 → Fin 3 → ℝ := fun _ _ ↦ 1 / 10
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
  have hα : 0 < uncertaintyAlpha P_K Δ := by
    rw [uncertaintyAlpha_apply]
    refine Real.log_pos ?_
    have hge := ratio_le_uncertaintyAlphaRatio (P_K := P_K) (Δ := Δ) (x := (0 : Fin 2))
      (x' := (1 : Fin 2)) (u := (1 : Fin 3)) (by norm_num [P_K, Δ])
    have hval : min 1 (P_K 0 1 + Δ 0 1) / (P_K 1 1 - Δ 1 1) = 3 := by norm_num [P_K, Δ]
    linarith
  have hpair_val : ∀ x x' : Fin 2,
      uncertaintyPairDelta P_K Δ x x' =
        if x' = 1 then (if x = 0 then 7 / 20 else 1 / 5) else 0 := by
    intro x x'
    classical
    rw [uncertaintyPairDelta_def, Finset.sum_filter, Fin.sum_univ_three]
    fin_cases x <;> fin_cases x' <;> norm_num [P_K, Δ]
  have hδ_pos : 0 < uncertaintyDeltaRaw P_K Δ := by
    have h01 : uncertaintyPairDelta P_K Δ 0 1 = 7 / 20 := by rw [hpair_val]; norm_num
    have hge := uncertaintyPairDelta_le_uncertaintyDeltaRaw P_K Δ 0 1
    linarith
  have hδ_lt : uncertaintyDeltaRaw P_K Δ < 1 := by
    rw [uncertaintyDeltaRaw_apply]
    have hle :
        (Finset.univ : Finset (Fin 2 × Fin 2)).sup' Finset.univ_nonempty
            (fun p ↦ uncertaintyPairDelta P_K Δ p.1 p.2) ≤ 7 / 20 := by
      refine Finset.sup'_le Finset.univ_nonempty _ fun p _ ↦ ?_
      rcases p with ⟨x, x'⟩
      rw [hpair_val x x']
      fin_cases x <;> fin_cases x' <;> norm_num
    linarith
  exact ⟨P_A, P_K, Δ, hP_A, hP_K, hne, hΔ_pos, hmat, hα, hδ_pos, hδ_lt,
    fun ε hε ↦ optimalCPL_le_uncertainty_dependencyTriadCPL hP_A hP_K
      (fun x u ↦ (hΔ_pos x u).le) hmat hα hδ_lt hε⟩

end UncertaintyUpperBound

end Papers.arxiv_2608_03737
