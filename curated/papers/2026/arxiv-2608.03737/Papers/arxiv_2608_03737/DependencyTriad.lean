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

public import Papers.arxiv_2608_03737.CalibrationAndTriad

/-!
# Zero-Budget Calibrated Limit, Dependency Triad Formula, and Monotonicity

This module formalizes the zero-budget calibration limit, the Dependency Triad $(\alpha, \beta,
\delta)$ CPL formula and its global upper-bound guarantee, and the coordinatewise monotonicity
and composition-supremum theorems from Section 4.2.4, Algorithm 2, Appendix G, Appendix H,
Appendix I, and Appendix J of Sandaru Jayawardana, Sennur Ulukus, Ming Ding, and Kanchana
Thilakarathna, *Dependency Triad: A Metric to Quantify the Dependencies Between Attributes for Local
Differential Privacy* (`arXiv:2608.03737v1`):

1. **Zero-budget calibration limit and $\gamma$ comparison (Corollary 4.5)**: positive-excess
   index set `posExcessSet` and probability sums `posExcessSumA`, `posExcessSumB`; total-variation
   and sparsity-slack relations; small-budget maximizer stability
   `maxCplObjective_eventually_eq_posExcess`; closed-form limit parameter `limitCalibratedBeta`;
   convergence `tendsto_calibratedBeta_nhdsWithin_zero` as $\varepsilon_0 \to 0^+$; and the
   sparsity-aware upper bound `limitCalibratedBeta_le_gamma` and
   `limitCalibratedBeta_posExcess_le_sparseGammaParam`.
2. **Dependency Triad $(\alpha, \beta, \delta)$ CPL formula and global upper bound (Corollary 4.6
   and Algorithm 2)**: piecewise closed-form `dependencyTriadCPL`, global upper-bound guarantee
   `pairwiseCPL_le_limit_dependencyTriadCPL` for every privacy budget $\varepsilon \ge 0$, and its
   sparsity-parameter specialization `pairwiseCPL_le_limit_sparse_dependencyTriadCPL`.
3. **Monotonicity in $\beta / \gamma$ (Corollary 4.7)**: exact linear-fractional determinant
   identity `alphaGammaDelta_gamma_det_eq` and monotonicity theorems
   `alphaGammaDeltaCPL_mono_gamma` and `dependencyTriadCPL_mono_beta`.
4. **Coordinatewise monotonicity in $\alpha$ and $\delta$ and supremum domination
   (Corollary J.1)**: `alphaGammaDeltaCPL_mono_alpha`, `alphaGammaDeltaCPL_mono_delta`,
   `dependencyTriadCPL_le_sup_left`, `dependencyTriadCPL_le_sup_right`, and
   `dependencyTriadCPL_sup_bounds`, together with a sparse non-degenerate witness on `Fin 3`.

## Main declarations

- `Papers.arxiv_2608_03737.posExcessSet`,
  `Papers.arxiv_2608_03737.posExcessSumA`,
  `Papers.arxiv_2608_03737.posExcessSumB`,
  `Papers.arxiv_2608_03737.posExcessSumB_lt_posExcessSumA`,
  `Papers.arxiv_2608_03737.sum_sub_le_posExcess_sub`,
  `Papers.arxiv_2608_03737.posExcessSumA_sub_posExcessSumB_eq_half_l1`,
  `Papers.arxiv_2608_03737.sparseDeltaParam_le_posExcess_sub`,
  `Papers.arxiv_2608_03737.maxCplObjective_eventually_eq_posExcess`,
  `Papers.arxiv_2608_03737.limitCalibratedBeta`,
  `Papers.arxiv_2608_03737.limitCalibratedBeta_denom_neg`,
  `Papers.arxiv_2608_03737.limitCalibratedBeta_num_neg`,
  `Papers.arxiv_2608_03737.limitCalibratedBeta_nonneg_of_delta_le_phi`,
  `Papers.arxiv_2608_03737.limitCalibratedBeta_posExcess_nonneg`,
  `Papers.arxiv_2608_03737.optGPrime_limitCalibratedBeta`,
  `Papers.arxiv_2608_03737.tendsto_calibratedGPrime_zero`,
  `Papers.arxiv_2608_03737.tendsto_calibratedBeta_nhdsWithin_zero`,
  `Papers.arxiv_2608_03737.limitCalibratedBeta_exp_sub_compl_ratio`,
  `Papers.arxiv_2608_03737.limitCalibratedBeta_le_gamma`,
  `Papers.arxiv_2608_03737.limitCalibratedBeta_posExcess_le_sparseGammaParam`:
  positive-excess subset sums, small-budget maximizer stability, zero-budget calibrated limit
  $\lim_{\varepsilon_0 \to 0^+} \beta$, and comparison with $\gamma$ (Corollary 4.5).
- `Papers.arxiv_2608_03737.dependencyTriadCPL`,
  `Papers.arxiv_2608_03737.pairwiseCPL_le_limit_dependencyTriadCPL`,
  `Papers.arxiv_2608_03737.pairwiseCPL_le_limit_sparse_dependencyTriadCPL`:
  Dependency Triad CPL formula (Corollary 4.6 and Algorithm 2) and global upper bound for all
  $\varepsilon \ge 0$.
- `Papers.arxiv_2608_03737.alphaGammaDelta_gamma_det_eq`,
  `Papers.arxiv_2608_03737.alphaGammaDeltaCPL_mono_gamma`,
  `Papers.arxiv_2608_03737.dependencyTriadCPL_mono_beta`:
  determinant identity and monotonicity in $\gamma / \beta$ (Corollary 4.7).
- `Papers.arxiv_2608_03737.alphaGammaDeltaCPL_mono_alpha`,
  `Papers.arxiv_2608_03737.alphaGammaDeltaCPL_mono_delta`,
  `Papers.arxiv_2608_03737.dependencyTriadCPL_le_sup_left`,
  `Papers.arxiv_2608_03737.dependencyTriadCPL_le_sup_right`,
  `Papers.arxiv_2608_03737.dependencyTriadCPL_sup_bounds`,
  `Papers.arxiv_2608_03737.exists_nondegenerate_dependency_triad_witness`:
  monotonicity in $\alpha$ and $\delta$, supremum upper-bound property (Corollary J.1), and
  sparse intended-domain non-vacuity witness.

## Source correspondence

From `arXiv:2608.03737`:

- Section 4.2.4 (`paper/4-methodology.tex:227-232`) and Appendix G (`main.tex:566-591`),
  Corollary 4.5: `posExcessSet`, `posExcessSumA`,
  `posExcessSumB`, `posExcessSumB_lt_posExcessSumA`, `sum_sub_le_posExcess_sub`,
  `posExcessSumA_sub_posExcessSumB_eq_half_l1`, `sparseDeltaParam_le_posExcess_sub`,
  `maxCplObjective_eventually_eq_posExcess`, `limitCalibratedBeta`,
  `limitCalibratedBeta_denom_neg`, `limitCalibratedBeta_num_neg`,
  `limitCalibratedBeta_nonneg_of_delta_le_phi`, `limitCalibratedBeta_posExcess_nonneg`,
  `optGPrime_limitCalibratedBeta`, `tendsto_calibratedGPrime_zero`,
  `tendsto_calibratedBeta_nhdsWithin_zero`, `limitCalibratedBeta_exp_sub_compl_ratio`,
  `limitCalibratedBeta_le_gamma`, `limitCalibratedBeta_posExcess_le_sparseGammaParam`.
- Section 4.2.4 (`paper/4-methodology.tex:237-251`), Algorithm 2 (`paper/algo_apl_with_DB.tex`),
  and Appendix H (`main.tex:593-597`), Corollary 4.6: `dependencyTriadCPL`,
  `pairwiseCPL_le_limit_dependencyTriadCPL`,
  `pairwiseCPL_le_limit_sparse_dependencyTriadCPL`.
- Section 4.2.4 (`paper/4-methodology.tex:253-257`) and Appendix I (`main.tex:599-616`),
  Corollary 4.7:
  `alphaGammaDelta_gamma_det_eq`, `alphaGammaDeltaCPL_mono_gamma`, `dependencyTriadCPL_mono_beta`.
- Appendix J (`main.tex:654-660`), Corollary J.1:
  `alphaGammaDeltaCPL_mono_alpha`, `alphaGammaDeltaCPL_mono_delta`,
  `dependencyTriadCPL_le_sup_left`, `dependencyTriadCPL_le_sup_right`,
  `dependencyTriadCPL_sup_bounds`.

## Formalization Notes

Corollary J.1 (`main.tex:654-660`) requires $\beta_1, \beta_2
\ge 0$ (`dependencyTriadCPL_sup_bounds`), which holds automatically for exact zero-uncertainty
Dependency Triads (`limitCalibratedBeta_posExcess_nonneg`) but fails for negative $\beta$ on
genuine uncertainty-aware Dependency Budgets; see Item 4 of `README.md#formalization-notes`
and `counterexample_corJ1_neg_beta` in `UncertaintyAlgorithms.lean`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2608_03737

open Filter InformationTheory ProbabilityTheory

/-! ### Zero-Budget Calibration Limit and $\gamma$ Upper Bound -/

section ZeroBudgetLimit

variable {XHat : Type*}

/-- Positive-excess index set $\{i \in \hat{\mathcal{X}} \mid G'_i < G_i\}$ selecting all
coordinates where $G$ strictly exceeds $G'$, avoiding division-by-zero issues on sparse supports. -/
@[expose]
noncomputable def posExcessSet [Fintype XHat] (G G' : XHat → ℝ) : Finset XHat := by
  classical
  exact Finset.univ.filter fun i ↦ G' i < G i

/-- Membership characterization for `posExcessSet`. -/
@[simp, grind =]
lemma mem_posExcessSet [Fintype XHat] (G G' : XHat → ℝ) (i : XHat) :
    i ∈ posExcessSet G G' ↔ G' i < G i := by
  classical
  simp [posExcessSet]

/-- Aggregate probability mass $\tilde{A} = \sum_{i : G'_i < G_i} G_i$ of $G$ on the
positive-excess set. -/
@[expose]
noncomputable def posExcessSumA [Fintype XHat] (G G' : XHat → ℝ) : ℝ :=
  ∑ i ∈ posExcessSet G G', G i

/-- Unfolding formula for `posExcessSumA`. -/
lemma posExcessSumA_def [Fintype XHat] (G G' : XHat → ℝ) :
    posExcessSumA G G' = ∑ i ∈ posExcessSet G G', G i := rfl

/-- Pointwise evaluation formula for `posExcessSumA`. -/
@[simp, grind =]
lemma posExcessSumA_apply [Fintype XHat] (G G' : XHat → ℝ) :
    posExcessSumA G G' = ∑ i ∈ posExcessSet G G', G i := rfl

/-- Aggregate probability mass $\tilde{B} = \sum_{i : G'_i < G_i} G'_i$ of $G'$ on the
positive-excess set. -/
@[expose]
noncomputable def posExcessSumB [Fintype XHat] (G G' : XHat → ℝ) : ℝ :=
  ∑ i ∈ posExcessSet G G', G' i

/-- Unfolding formula for `posExcessSumB`. -/
lemma posExcessSumB_def [Fintype XHat] (G G' : XHat → ℝ) :
    posExcessSumB G G' = ∑ i ∈ posExcessSet G G', G' i := rfl

/-- Pointwise evaluation formula for `posExcessSumB`. -/
@[simp, grind =]
lemma posExcessSumB_apply [Fintype XHat] (G G' : XHat → ℝ) :
    posExcessSumB G G' = ∑ i ∈ posExcessSet G G', G' i := rfl

/-- Non-strict ordering $\tilde{B} \le \tilde{A}$ on the positive-excess set. -/
lemma posExcessSumB_le_posExcessSumA [Fintype XHat] (G G' : XHat → ℝ) :
    posExcessSumB G G' ≤ posExcessSumA G G' := by
  rw [posExcessSumB_apply, posExcessSumA_apply]
  exact Finset.sum_le_sum fun i hi ↦ ((mem_posExcessSet G G' i).mp hi).le

private lemma exists_lt_of_ne_probDist [Fintype XHat] {G G' : XHat → ℝ}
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

/-- Strict inequality $\tilde{B} < \tilde{A}$ for distinct probability distributions $G \ne G'$. -/
theorem posExcessSumB_lt_posExcessSumA [Fintype XHat] {G G' : XHat → ℝ}
    (hG : IsProbDist G) (hG' : IsProbDist G') (hne : G ≠ G') :
    posExcessSumB G G' < posExcessSumA G G' := by
  obtain ⟨i₀, hi₀⟩ := exists_lt_of_ne_probDist hG hG' hne
  have hneSet : (posExcessSet G G').Nonempty := ⟨i₀, (mem_posExcessSet G G' i₀).mpr hi₀⟩
  rw [posExcessSumB_apply, posExcessSumA_apply]
  exact Finset.sum_lt_sum_of_nonempty hneSet fun i hi ↦ (mem_posExcessSet G G' i).mp hi

private lemma posExcess_sub_eq_sum_max [Fintype XHat] (G G' : XHat → ℝ) :
    posExcessSumA G G' - posExcessSumB G G' = ∑ i : XHat, max (G i - G' i) 0 := by
  classical
  rw [posExcessSumA_apply, posExcessSumB_apply, ← Finset.sum_sub_distrib]
  have hfilter :
      ∑ i ∈ posExcessSet G G', (G i - G' i) =
        ∑ i : XHat, if i ∈ posExcessSet G G' then G i - G' i else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext i
    simp
  rw [hfilter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : G' i < G i
  · have hmem : i ∈ posExcessSet G G' := (mem_posExcessSet G G' i).mpr hi
    simp only [hmem, ↓reduceIte]
    exact (max_eq_left (sub_nonneg.mpr hi.le)).symm
  · have hnmem : i ∉ posExcessSet G G' := by rwa [mem_posExcessSet]
    simp only [hnmem, ↓reduceIte]
    exact (max_eq_right (sub_nonpos.mpr (not_lt.mp hi))).symm

/-- Every subset mass difference $\sum_{i \in S} G_i - \sum_{i \in S} G'_i$ is maximized on
`posExcessSet G G'`. -/
theorem sum_sub_le_posExcess_sub [Fintype XHat] (G G' : XHat → ℝ) (S : Finset XHat) :
    (∑ i ∈ S, G i) - (∑ i ∈ S, G' i) ≤ posExcessSumA G G' - posExcessSumB G G' := by
  rw [← Finset.sum_sub_distrib, posExcess_sub_eq_sum_max]
  calc
    ∑ i ∈ S, (G i - G' i) ≤ ∑ i ∈ S, max (G i - G' i) 0 :=
      Finset.sum_le_sum fun i _ ↦ le_max_left _ _
    _ ≤ ∑ i : XHat, max (G i - G' i) 0 :=
      Finset.sum_le_univ_sum_of_nonneg fun i ↦ le_max_right _ _

private lemma posExcess_sub_comm [Fintype XHat] {G G' : XHat → ℝ}
    (hG : IsProbDist G) (hG' : IsProbDist G') :
    posExcessSumA G' G - posExcessSumB G' G = posExcessSumA G G' - posExcessSumB G G' := by
  have hdiff :
      (posExcessSumA G G' - posExcessSumB G G') - (posExcessSumA G' G - posExcessSumB G' G) =
        ∑ i : XHat, (G i - G' i) := by
    rw [posExcess_sub_eq_sum_max G G', posExcess_sub_eq_sum_max G' G, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases le_total (G' i) (G i) with h | h
    · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h), sub_zero]
    · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
      ring
  rw [Finset.sum_sub_distrib, hG.sum_eq_one, hG'.sum_eq_one, sub_self] at hdiff
  linarith

/-- Total-variation identity: for probability distributions $G, G'$,
$\tilde{A} - \tilde{B} = \frac{1}{2} \sum_{i \in \hat{\mathcal{X}}} |G_i - G'_i|$. -/
theorem posExcessSumA_sub_posExcessSumB_eq_half_l1 [Fintype XHat] {G G' : XHat → ℝ}
    (hG : IsProbDist G) (hG' : IsProbDist G') :
    posExcessSumA G G' - posExcessSumB G G' = (1 / 2 : ℝ) * ∑ i : XHat, |G i - G' i| := by
  have hdouble :
      (posExcessSumA G G' - posExcessSumB G G') + (posExcessSumA G' G - posExcessSumB G' G) =
        ∑ i : XHat, |G i - G' i| := by
    rw [posExcess_sub_eq_sum_max G G', posExcess_sub_eq_sum_max G' G, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases le_total (G' i) (G i) with h | h
    · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h), add_zero,
        abs_of_nonneg (sub_nonneg.mpr h)]
    · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h), zero_add,
        abs_of_nonpos (sub_nonpos.mpr h)]
      ring
  rw [posExcess_sub_comm hG hG'] at hdouble
  linarith

/-- The aggregate sparsity parameter satisfies
$\mathrm{sparseDeltaParam}(G, G') \le \tilde{A} - \tilde{B}$ for any pair of probability
distributions $G, G'$. -/
theorem sparseDeltaParam_le_posExcess_sub [Fintype XHat] {G G' : XHat → ℝ}
    (hG : IsProbDist G) (hG' : IsProbDist G') :
    sparseDeltaParam G G' ≤ posExcessSumA G G' - posExcessSumB G G' := by
  rw [sparseDeltaParam_apply]
  refine max_le ?_ ?_
  · rw [posExcess_sub_eq_sum_max G G']
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [tildeDeltaVec_apply]
    split_ifs with h0
    · rw [h0, sub_zero]
      exact le_max_left _ _
    · exact le_max_right _ _
  · rw [← posExcess_sub_comm hG hG', posExcess_sub_eq_sum_max G' G]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [hatDeltaVec_apply]
    split_ifs with h0
    · rw [h0, sub_zero]
      exact le_max_left _ _
    · exact le_max_right _ _

private lemma posExcess_eq_subset_shift [Fintype XHat] {G G' : XHat → ℝ}
    (hG : IsProbDist G) {S : Finset XHat}
    (heq : (∑ i ∈ S, G i) - (∑ i ∈ S, G' i) = posExcessSumA G G' - posExcessSumB G G') :
    ∃ c : ℝ, 0 ≤ c ∧
      ∑ i ∈ S, G i = posExcessSumA G G' + c ∧
      ∑ i ∈ S, G' i = posExcessSumB G G' + c := by
  classical
  let P : Finset XHat := posExcessSet G G'
  have hP_split :
      ∑ i ∈ P, (G i - G' i) =
        (∑ i ∈ P ∩ S, (G i - G' i)) + ∑ i ∈ P \ S, (G i - G' i) := by
    have h := Finset.sum_sdiff (s₁ := P ∩ S) (s₂ := P) (f := fun i ↦ G i - G' i)
      Finset.inter_subset_left
    rw [Finset.sdiff_inter_self_left] at h
    linarith
  have hS_split :
      ∑ i ∈ S, (G i - G' i) =
        (∑ i ∈ S ∩ P, (G i - G' i)) + ∑ i ∈ S \ P, (G i - G' i) := by
    have h := Finset.sum_sdiff (s₁ := S ∩ P) (s₂ := S) (f := fun i ↦ G i - G' i)
      Finset.inter_subset_left
    rw [Finset.sdiff_inter_self_left] at h
    linarith
  have hdiff_zero :
      (∑ i ∈ P \ S, (G i - G' i)) + ∑ i ∈ S \ P, (G' i - G i) = 0 := by
    have hneg : ∑ i ∈ S \ P, (G' i - G i) = -∑ i ∈ S \ P, (G i - G' i) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hP_eq : posExcessSumA G G' - posExcessSumB G G' = ∑ i ∈ P, (G i - G' i) := by
      rw [posExcessSumA_apply, posExcessSumB_apply, ← Finset.sum_sub_distrib]
    have hS_eq : (∑ i ∈ S, G i) - (∑ i ∈ S, G' i) = ∑ i ∈ S, (G i - G' i) :=
      (Finset.sum_sub_distrib _ _).symm
    rw [Finset.inter_comm S P] at hS_split
    linarith
  have hP_nonneg : ∀ i ∈ P \ S, 0 ≤ G i - G' i := fun i hi ↦
    sub_nonneg.mpr ((mem_posExcessSet G G' i).mp (Finset.mem_sdiff.mp hi).1).le
  have hS_nonneg : ∀ i ∈ S \ P, 0 ≤ G' i - G i := fun i hi ↦ by
    have hnot : i ∉ P := (Finset.mem_sdiff.mp hi).2
    rw [mem_posExcessSet] at hnot
    exact sub_nonneg.mpr (not_lt.mp hnot)
  have hsumP_zero : ∑ i ∈ P \ S, (G i - G' i) = 0 := by
    linarith [Finset.sum_nonneg hP_nonneg, Finset.sum_nonneg hS_nonneg]
  have hsumS_zero : ∑ i ∈ S \ P, (G' i - G i) = 0 := by linarith
  have hP_sub_S : P ⊆ S := by
    intro i hiP
    by_contra hiS
    have hi : i ∈ P \ S := Finset.mem_sdiff.mpr ⟨hiP, hiS⟩
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg hP_nonneg).mp hsumP_zero i hi
    have hlt := (mem_posExcessSet G G' i).mp hiP
    linarith
  have hS_eq_on_diff : ∀ i ∈ S \ P, G i = G' i := fun i hi ↦ by
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg hS_nonneg).mp hsumS_zero i hi
    linarith
  refine ⟨∑ i ∈ S \ P, G i, Finset.sum_nonneg fun i _ ↦ hG.nonneg i, ?_, ?_⟩
  · have hs := Finset.sum_sdiff (f := G) hP_sub_S
    rw [posExcessSumA_apply]
    linarith
  · have hs := Finset.sum_sdiff (f := G') hP_sub_S
    have hcongr : ∑ i ∈ S \ P, G' i = ∑ i ∈ S \ P, G i :=
      Finset.sum_congr rfl fun i hi ↦ (hS_eq_on_diff i hi).symm
    rw [posExcessSumB_apply]
    linarith

/-- Small-budget maximizer stability: for any probability distributions $G, G'$, the subset
`posExcessSet G G'` achieves `maxCplObjective G G' ε₀` for all sufficiently small $\varepsilon_0
> 0$. -/
theorem maxCplObjective_eventually_eq_posExcess [Fintype XHat] {G G' : XHat → ℝ}
    (hG : IsProbDist G) (hG' : IsProbDist G') :
    ∀ᶠ ε₀ in nhdsWithin 0 (Set.Ioi 0),
      maxCplObjective G G' ε₀ = cplObjective (posExcessSet G G') G G' ε₀ := by
  have hall : ∀ S : Finset XHat,
      ∀ᶠ ε₀ in nhdsWithin 0 (Set.Ioi 0),
        cplObjective S G G' ε₀ ≤ cplObjective (posExcessSet G G') G G' ε₀ := by
    intro S
    let A_pos : ℝ := posExcessSumA G G'
    let B_pos : ℝ := posExcessSumB G G'
    let A_S : ℝ := ∑ i ∈ S, G i
    let B_S : ℝ := ∑ i ∈ S, G' i
    have hle : A_S - B_S ≤ A_pos - B_pos := sum_sub_le_posExcess_sub G G' S
    rcases hle.eq_or_lt with heq | hlt
    · obtain ⟨c, hc0, hA_eq, hB_eq⟩ := posExcess_eq_subset_shift hG heq
      have hAB_pos : 0 ≤ A_pos - B_pos := sub_nonneg.mpr (posExcessSumB_le_posExcessSumA G G')
      filter_upwards [self_mem_nhdsWithin] with ε₀ hε₀
      rw [cplObjective_eq_linearFractional hG hG', cplObjective_eq_linearFractional hG hG']
      have hdS : 0 < 1 + (Real.exp ε₀ - 1) * B_S := one_add_exp_sub_one_mul_sum_pos hG' S ε₀
      have hdP : 0 < 1 + (Real.exp ε₀ - 1) * B_pos :=
        one_add_exp_sub_one_mul_sum_pos hG' (posExcessSet G G') ε₀
      change (1 + (Real.exp ε₀ - 1) * A_S) / (1 + (Real.exp ε₀ - 1) * B_S) ≤
        (1 + (Real.exp ε₀ - 1) * A_pos) / (1 + (Real.exp ε₀ - 1) * B_pos)
      rw [div_le_div_iff₀ hdS hdP]
      have hdiff :
          (1 + (Real.exp ε₀ - 1) * A_pos) * (1 + (Real.exp ε₀ - 1) * B_S) -
              (1 + (Real.exp ε₀ - 1) * A_S) * (1 + (Real.exp ε₀ - 1) * B_pos) =
            (Real.exp ε₀ - 1) ^ 2 * (c * (A_pos - B_pos)) := by
        dsimp only [A_S, B_S, A_pos, B_pos]
        rw [hA_eq, hB_eq]
        ring
      have hsq : 0 ≤ (Real.exp ε₀ - 1) ^ 2 := sq_nonneg _
      linarith [mul_nonneg hsq (mul_nonneg hc0 hAB_pos)]
    · let d : ℝ := (A_pos - B_pos) - (A_S - B_S)
      let M : ℝ := |A_pos * B_S - A_S * B_pos| + 1
      have hd : 0 < d := sub_pos.mpr hlt
      have hM : 0 < M := by positivity
      let δ₀ : ℝ := Real.log (1 + d / M)
      have hδ₀ : 0 < δ₀ := Real.log_pos (by linarith [div_pos hd hM])
      filter_upwards [Ioo_mem_nhdsGT hδ₀] with ε₀ hε₀
      rw [cplObjective_eq_linearFractional hG hG', cplObjective_eq_linearFractional hG hG']
      have hdS : 0 < 1 + (Real.exp ε₀ - 1) * B_S := one_add_exp_sub_one_mul_sum_pos hG' S ε₀
      have hdP : 0 < 1 + (Real.exp ε₀ - 1) * B_pos :=
        one_add_exp_sub_one_mul_sum_pos hG' (posExcessSet G G') ε₀
      change (1 + (Real.exp ε₀ - 1) * A_S) / (1 + (Real.exp ε₀ - 1) * B_S) ≤
        (1 + (Real.exp ε₀ - 1) * A_pos) / (1 + (Real.exp ε₀ - 1) * B_pos)
      rw [div_le_div_iff₀ hdS hdP]
      have ht_pos : 0 < Real.exp ε₀ - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε₀.1)
      have ht_lt : Real.exp ε₀ - 1 < d / M := by
        have hexp_lt : Real.exp ε₀ < Real.exp δ₀ := Real.exp_lt_exp.mpr hε₀.2
        rw [Real.exp_log (by linarith [div_pos hd hM])] at hexp_lt
        linarith
      have htM_lt : (Real.exp ε₀ - 1) * M < d := (lt_div_iff₀ hM).mp ht_lt
      have habs : -(A_pos * B_S - A_S * B_pos) ≤ |A_pos * B_S - A_S * B_pos| :=
        neg_le_abs _
      have hlin : 0 < d + (Real.exp ε₀ - 1) * (A_pos * B_S - A_S * B_pos) := by
        nlinarith
      have hdiff :
          (1 + (Real.exp ε₀ - 1) * A_pos) * (1 + (Real.exp ε₀ - 1) * B_S) -
              (1 + (Real.exp ε₀ - 1) * A_S) * (1 + (Real.exp ε₀ - 1) * B_pos) =
            (Real.exp ε₀ - 1) * (d + (Real.exp ε₀ - 1) * (A_pos * B_S - A_S * B_pos)) := by
        dsimp only [d]
        ring
      linarith [mul_pos ht_pos hlin]
  filter_upwards [Filter.eventually_all.mpr hall] with ε₀ hε₀
  exact le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun S _ ↦ hε₀ S)
    (le_maxCplObjective (posExcessSet G G') G G' ε₀)

/-- Zero-budget calibrated lower-level parameter
$\beta_0(\alpha, \delta, \varphi) =
\ln \frac{1 + \varphi + e^\alpha(-1 + \delta) - 2\delta}{1 + (-1 + \varphi) e^\alpha - \delta}$
obtained as $\varepsilon_0 \to 0^+$. -/
@[expose]
noncomputable def limitCalibratedBeta (α δ φ : ℝ) : ℝ :=
  Real.log ((1 + φ + Real.exp α * (-1 + δ) - 2 * δ) / (1 + (-1 + φ) * Real.exp α - δ))

/-- Unfolding formula for `limitCalibratedBeta`. -/
lemma limitCalibratedBeta_def (α δ φ : ℝ) :
    limitCalibratedBeta α δ φ =
      Real.log ((1 + φ + Real.exp α * (-1 + δ) - 2 * δ) /
        (1 + (-1 + φ) * Real.exp α - δ)) := rfl

/-- Pointwise evaluation formula for `limitCalibratedBeta`. -/
@[simp, grind =]
lemma limitCalibratedBeta_apply (α δ φ : ℝ) :
    limitCalibratedBeta α δ φ =
      Real.log ((1 + φ + Real.exp α * (-1 + δ) - 2 * δ) /
        (1 + (-1 + φ) * Real.exp α - δ)) := rfl

/-- Strict negativity of the denominator $1 + (-1 + (A - B)) e^\alpha - \delta$ in
`limitCalibratedBeta α δ (A - B)` whenever $\alpha > 0$, $A < 1$, and
$A \le e^\alpha B + \delta$. -/
lemma limitCalibratedBeta_denom_neg {α δ A B : ℝ}
    (hα : 0 < α) (hA_lt : A < 1) (hupper : A ≤ Real.exp α * B + δ) :
    1 + (-1 + (A - B)) * Real.exp α - δ < 0 := by
  have hexp : 0 < Real.exp α - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hα)
  have h1A : 0 < 1 - A := sub_pos.mpr hA_lt
  have hslack : 0 ≤ Real.exp α * B + δ - A := sub_nonneg.mpr hupper
  have hid :
      -(1 + (-1 + (A - B)) * Real.exp α - δ) =
        (Real.exp α - 1) * (1 - A) + (Real.exp α * B + δ - A) := by ring
  nlinarith [mul_pos hexp h1A]

/-- Strict negativity of the numerator $1 + \varphi + e^\alpha(-1 + \delta) - 2\delta$ in
`limitCalibratedBeta α δ φ` whenever $\alpha > 0$, $\delta < 1$, and the denominator is negative. -/
lemma limitCalibratedBeta_num_neg {α δ φ : ℝ}
    (hα : 0 < α) (hδ1 : δ < 1) (hden : 1 + (-1 + φ) * Real.exp α - δ < 0) :
    1 + φ + Real.exp α * (-1 + δ) - 2 * δ < 0 := by
  have hexp : 1 < Real.exp α := Real.one_lt_exp_iff.mpr hα
  have hid_num :
      -(1 + φ + Real.exp α * (-1 + δ) - 2 * δ) =
        (Real.exp α - 1) * (1 - δ) - (φ - δ) := by ring
  have hid_den :
      -(1 + (-1 + φ) * Real.exp α - δ) =
        (Real.exp α - 1) * (1 - δ) - Real.exp α * (φ - δ) := by ring
  rcases le_or_gt δ φ with hφ | hφ
  · have hdiff : 0 ≤ φ - δ := sub_nonneg.mpr hφ
    nlinarith
  · have hdiff : 0 < δ - φ := sub_pos.mpr hφ
    nlinarith [mul_pos (sub_pos.mpr hexp) (sub_pos.mpr hδ1)]

/-- Exponential of `limitCalibratedBeta α δ φ` when $\alpha > 0$, $\delta < 1$, and the
denominator $1 + (-1 + \varphi) e^\alpha - \delta$ is negative. -/
lemma exp_limitCalibratedBeta_eq {α δ φ : ℝ}
    (hα : 0 < α) (hδ1 : δ < 1) (hden : 1 + (-1 + φ) * Real.exp α - δ < 0) :
    Real.exp (limitCalibratedBeta α δ φ) =
      (1 + φ + Real.exp α * (-1 + δ) - 2 * δ) / (1 + (-1 + φ) * Real.exp α - δ) := by
  have hnum := limitCalibratedBeta_num_neg hα hδ1 hden
  rw [limitCalibratedBeta_apply, Real.exp_log (div_pos_of_neg_of_neg hnum hden)]

/-- Strict positivity of $\alpha + \mathrm{limitCalibratedBeta}(\alpha, \delta, \varphi)$ whenever
$\alpha > 0$, $\delta < 1$, and $1 + (-1 + \varphi) e^\alpha - \delta < 0$. -/
lemma add_limitCalibratedBeta_pos {α δ φ : ℝ}
    (hα : 0 < α) (hδ1 : δ < 1) (hden : 1 + (-1 + φ) * Real.exp α - δ < 0) :
    0 < α + limitCalibratedBeta α δ φ := by
  rw [← Real.one_lt_exp_iff, Real.exp_add, exp_limitCalibratedBeta_eq hα hδ1 hden, mul_div_assoc',
    one_lt_div_of_neg hden]
  have hid :
      (1 + (-1 + φ) * Real.exp α - δ) -
          Real.exp α * (1 + φ + Real.exp α * (-1 + δ) - 2 * δ) =
        (1 - δ) * (Real.exp α - 1) ^ 2 := by ring
  have hpos : 0 < (1 - δ) * (Real.exp α - 1) ^ 2 :=
    mul_pos (sub_pos.mpr hδ1) (sq_pos_of_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr hα)))
  linarith

/-- Intersection coordinate identity at the zero-budget calibrated parameter:
`optGPrime α (limitCalibratedBeta α δ φ) δ = (φ - δ) / (Real.exp α - 1)` together with
`0 < α + limitCalibratedBeta α δ φ`. -/
theorem optGPrime_limitCalibratedBeta {α δ φ : ℝ}
    (hα : 0 < α) (hδ1 : δ < 1) (hden : 1 + (-1 + φ) * Real.exp α - δ < 0) :
    optGPrime α (limitCalibratedBeta α δ φ) δ = (φ - δ) / (Real.exp α - 1) ∧
      0 < α + limitCalibratedBeta α δ φ := by
  have hαβ := add_limitCalibratedBeta_pos hα hδ1 hden
  refine ⟨?_, hαβ⟩
  have hexp_beta := exp_limitCalibratedBeta_eq hα hδ1 hden
  have hsub_ne : Real.exp (α + limitCalibratedBeta α δ φ) - 1 ≠ 0 :=
    sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr hαβ).ne'
  have hexpα_ne : Real.exp α - 1 ≠ 0 :=
    sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr hα).ne'
  rw [optGPrime_apply, div_eq_div_iff hsub_ne hexpα_ne, Real.exp_add, hexp_beta]
  apply mul_right_cancel₀ hden.ne
  have hdiv := div_mul_cancel₀ (1 + φ + Real.exp α * (-1 + δ) - 2 * δ) hden.ne
  linear_combination
    ((1 - δ) * (Real.exp α - 1) - (φ - δ) * Real.exp α) * hdiv

/-- Whenever $\alpha > 0$, $\delta \le \varphi$, and the denominator of `limitCalibratedBeta` is
strictly negative, the zero-budget calibrated lower-level parameter is nonnegative:
$0 \le \mathrm{limitCalibratedBeta}(\alpha, \delta, \varphi)$. -/
theorem limitCalibratedBeta_nonneg_of_delta_le_phi {α δ φ : ℝ}
    (hα : 0 < α) (hδφ : δ ≤ φ) (hden : 1 + (-1 + φ) * Real.exp α - δ < 0) :
    0 ≤ limitCalibratedBeta α δ φ := by
  rw [limitCalibratedBeta_apply]
  refine Real.log_nonneg ?_
  rw [one_le_div_of_neg hden]
  have hdiff :
      (1 + (-1 + φ) * Real.exp α - δ) - (1 + φ + Real.exp α * (-1 + δ) - 2 * δ) =
        (φ - δ) * (Real.exp α - 1) := by ring
  have hprod : 0 ≤ (φ - δ) * (Real.exp α - 1) :=
    mul_nonneg (sub_nonneg.mpr hδφ) (sub_pos.mpr (Real.one_lt_exp_iff.mpr hα)).le
  linarith

/-- Zero-budget limit of the calibrated intersection coordinate:
$\lim_{\varepsilon_0 \to 0^+} \mathrm{calibratedGPrime}(\alpha, \delta, \varepsilon_0, A, B) =
\frac{A - B - \delta}{e^\alpha - 1}$ for $\alpha > 0$. -/
theorem tendsto_calibratedGPrime_zero {α δ A B : ℝ} (hα : 0 < α) :
    Tendsto (fun ε₀ ↦ calibratedGPrime α δ ε₀ A B) (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((A - B - δ) / (Real.exp α - 1))) := by
  have hnum_cont : Continuous (fun ε₀ : ℝ ↦ A - δ + B * (-1 + δ - Real.exp ε₀ * δ)) := by
    fun_prop
  have hden_cont :
      Continuous (fun ε₀ : ℝ ↦ -1 + A - A * Real.exp ε₀ +
        Real.exp α * (1 + B * (-1 + Real.exp ε₀))) := by
    fun_prop
  have hnum :
      Tendsto (fun ε₀ ↦ A - δ + B * (-1 + δ - Real.exp ε₀ * δ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (A - B - δ)) := by
    convert (hnum_cont.tendsto 0).mono_left nhdsWithin_le_nhds using 2
    rw [Real.exp_zero]
    ring
  have hden :
      Tendsto (fun ε₀ ↦ -1 + A - A * Real.exp ε₀ + Real.exp α * (1 + B * (-1 + Real.exp ε₀)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.exp α - 1)) := by
    convert (hden_cont.tendsto 0).mono_left nhdsWithin_le_nhds using 2
    rw [Real.exp_zero]
    ring
  have hden_ne : Real.exp α - 1 ≠ 0 := sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr hα).ne'
  simpa only [calibratedGPrime_apply, Pi.div_def] using hnum.div hden hden_ne

/-- Zero-budget limit of the calibrated lower-level parameter $\beta$: as $\varepsilon_0 \to 0^+$,
`calibratedBeta α δ ε₀ (pairwiseCPL G G' ε₀)` converges to
`limitCalibratedBeta α δ (posExcessSumA G G' - posExcessSumB G G')`. -/
theorem tendsto_calibratedBeta_nhdsWithin_zero [Fintype XHat] {G G' : XHat → ℝ} {α δ : ℝ}
    (hG : IsProbDist G) (hG' : IsProbDist G')
    (hα : 0 < α) (hδ1 : δ < 1)
    (hA_lt : posExcessSumA G G' < 1)
    (hupper : posExcessSumA G G' ≤ Real.exp α * posExcessSumB G G' + δ) :
    Tendsto (fun ε₀ ↦ calibratedBeta α δ ε₀ (pairwiseCPL G G' ε₀))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (limitCalibratedBeta α δ (posExcessSumA G G' - posExcessSumB G G'))) := by
  let A_pos : ℝ := posExcessSumA G G'
  let B_pos : ℝ := posExcessSumB G G'
  let φ : ℝ := A_pos - B_pos
  have hexpα_pos : 0 < Real.exp α - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hα)
  have hden_neg : 1 + (-1 + φ) * Real.exp α - δ < 0 :=
    limitCalibratedBeta_denom_neg hα hA_lt hupper
  have hnum_neg : 1 + φ + Real.exp α * (-1 + δ) - 2 * δ < 0 :=
    limitCalibratedBeta_num_neg hα hδ1 hden_neg
  have hbranch_ev : ∀ᶠ ε₀ in nhdsWithin 0 (Set.Ioi 0),
      0 < Real.exp α - 1 - δ * (Real.exp ε₀ - 1) := by
    have hcont_fn : Continuous (fun ε₀ : ℝ ↦ Real.exp α - 1 - δ * (Real.exp ε₀ - 1)) := by
      fun_prop
    have hcont :
        Tendsto (fun ε₀ ↦ Real.exp α - 1 - δ * (Real.exp ε₀ - 1))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.exp α - 1)) := by
      convert (hcont_fn.tendsto 0).mono_left nhdsWithin_le_nhds using 2
      rw [Real.exp_zero]
      ring
    exact hcont.eventually (lt_mem_nhds hexpα_pos)
  have hev_eq :
      (fun ε₀ ↦ Real.log ((1 - δ - calibratedGPrime α δ ε₀ A_pos B_pos) /
        (1 - δ - Real.exp α * calibratedGPrime α δ ε₀ A_pos B_pos)))
      =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
      (fun ε₀ ↦ calibratedBeta α δ ε₀ (pairwiseCPL G G' ε₀)) := by
    filter_upwards [self_mem_nhdsWithin, maxCplObjective_eventually_eq_posExcess hG hG',
      hbranch_ev] with ε₀ hε₀ hmax hbranch
    have hε₀_pos : 0 < ε₀ := hε₀
    have hD_pos := calibratedGPrime_denom_pos hε₀_pos.le hupper hbranch
    have hB_pos : 0 < 1 + B_pos * (Real.exp ε₀ - 1) := by
      have h0 : 0 ≤ B_pos := hG'.sum_finset_nonneg (posExcessSet G G')
      linarith [mul_nonneg h0 (sub_pos.mpr (Real.one_lt_exp_iff.mpr hε₀_pos)).le]
    have hl :
        Real.exp (pairwiseCPL G G' ε₀) =
          (1 + A_pos * (Real.exp ε₀ - 1)) / (1 + B_pos * (Real.exp ε₀ - 1)) := by
      rw [pairwiseCPL_apply, Real.exp_log (maxCplObjective_pos hG hG' ε₀), hmax,
        cplObjective_eq_linearFractional hG hG', ← posExcessSumA_apply, ← posExcessSumB_apply]
      congr 1 <;> dsimp only [A_pos, B_pos] <;> ring
    rw [calibratedBeta_apply,
      calibratedBeta_arg_eq_calibratedGPrime hε₀_pos.ne' hB_pos.ne' hD_pos.ne' hl]
  refine Tendsto.congr' hev_eq ?_
  have hg := tendsto_calibratedGPrime_zero (α := α) (δ := δ) (A := A_pos) (B := B_pos) hα
  have hnum_t :
      Tendsto (fun ε₀ ↦ 1 - δ - calibratedGPrime α δ ε₀ A_pos B_pos)
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (1 - δ - (φ - δ) / (Real.exp α - 1))) :=
    tendsto_const_nhds.sub hg
  have hden_t :
      Tendsto (fun ε₀ ↦ 1 - δ - Real.exp α * calibratedGPrime α δ ε₀ A_pos B_pos)
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (1 - δ - Real.exp α * ((φ - δ) / (Real.exp α - 1)))) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.mul hg)
  have hnum_eq :
      1 - δ - (φ - δ) / (Real.exp α - 1) =
        -(1 + φ + Real.exp α * (-1 + δ) - 2 * δ) / (Real.exp α - 1) := by
    field_simp [hexpα_pos.ne']
    ring
  have hden_eq :
      1 - δ - Real.exp α * ((φ - δ) / (Real.exp α - 1)) =
        -(1 + (-1 + φ) * Real.exp α - δ) / (Real.exp α - 1) := by
    field_simp [hexpα_pos.ne']
    ring
  have hden_lim_pos : 0 < 1 - δ - Real.exp α * ((φ - δ) / (Real.exp α - 1)) := by
    rw [hden_eq]
    exact div_pos (neg_pos.mpr hden_neg) hexpα_pos
  have hratio_eq :
      (1 - δ - (φ - δ) / (Real.exp α - 1)) /
          (1 - δ - Real.exp α * ((φ - δ) / (Real.exp α - 1))) =
        (1 + φ + Real.exp α * (-1 + δ) - 2 * δ) / (1 + (-1 + φ) * Real.exp α - δ) := by
    rw [hnum_eq, hden_eq, div_div_div_cancel_right₀ hexpα_pos.ne', neg_div_neg_eq]
  have hratio_pos :
      0 < (1 + φ + Real.exp α * (-1 + δ) - 2 * δ) / (1 + (-1 + φ) * Real.exp α - δ) :=
    div_pos_of_neg_of_neg hnum_neg hden_neg
  have hdiv_t := hnum_t.div hden_t hden_lim_pos.ne'
  rw [hratio_eq] at hdiv_t
  rw [limitCalibratedBeta_apply]
  exact hdiv_t.log hratio_pos.ne'

/-- Sparsity-aware algebraic comparison identity between the exponential of `limitCalibratedBeta`
at $\varphi = A - B$ and the complementary-mass ratio $\frac{1 - B - \delta}{1 - A}$. -/
lemma limitCalibratedBeta_exp_sub_compl_ratio {α δ A B : ℝ}
    (hα : 0 < α) (hδ1 : δ < 1) (hA_lt : A < 1) (hupper : A ≤ Real.exp α * B + δ) :
    Real.exp (limitCalibratedBeta α δ (A - B)) - (1 - B - δ) / (1 - A) =
      (A - B - δ) * (Real.exp α * B + δ - A) /
        ((1 + (-1 + (A - B)) * Real.exp α - δ) * (1 - A)) := by
  have hden : 1 + (-1 + (A - B)) * Real.exp α - δ < 0 :=
    limitCalibratedBeta_denom_neg hα hA_lt hupper
  have h1A : 1 - A ≠ 0 := (sub_pos.mpr hA_lt).ne'
  rw [exp_limitCalibratedBeta_eq hα hδ1 hden, div_sub_div _ _ hden.ne h1A]
  congr 1
  ring

/-- Upper bound $\mathrm{limitCalibratedBeta}(\alpha, \delta, A - B) \le \gamma$ under the
sparsity-aware upper and complementary slack constraints (valid for both $A - B \ge \delta$ and
$A - B < \delta$). -/
theorem limitCalibratedBeta_le_gamma {α γ δ A B : ℝ}
    (hα : 0 < α) (hγ : 0 ≤ γ) (hδ1 : δ < 1) (hA_lt : A < 1)
    (hupper : A ≤ Real.exp α * B + δ) (hcompl : 1 - B ≤ Real.exp γ * (1 - A) + δ) :
    limitCalibratedBeta α δ (A - B) ≤ γ := by
  have hden : 1 + (-1 + (A - B)) * Real.exp α - δ < 0 :=
    limitCalibratedBeta_denom_neg hα hA_lt hupper
  have h1A : 0 < 1 - A := sub_pos.mpr hA_lt
  rcases le_or_gt δ (A - B) with hge | hlt
  · rw [← Real.exp_le_exp]
    have hsub :
        Real.exp (limitCalibratedBeta α δ (A - B)) - (1 - B - δ) / (1 - A) ≤ 0 := by
      rw [limitCalibratedBeta_exp_sub_compl_ratio hα hδ1 hA_lt hupper]
      exact div_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (sub_nonneg.mpr hge) (sub_nonneg.mpr hupper))
        (mul_neg_of_neg_of_pos hden h1A).le
    have hratio_le : (1 - B - δ) / (1 - A) ≤ Real.exp γ := by
      rw [div_le_iff₀ h1A]
      linarith
    linarith
  · have hlt_zero : limitCalibratedBeta α δ (A - B) < 0 := by
      rw [← Real.exp_lt_one_iff, exp_limitCalibratedBeta_eq hα hδ1 hden,
        div_lt_one_of_neg hden]
      have hid :
          (1 + (A - B) + Real.exp α * (-1 + δ) - 2 * δ) -
              (1 + (-1 + (A - B)) * Real.exp α - δ) =
            (δ - (A - B)) * (Real.exp α - 1) := by ring
      have hpos : 0 < (δ - (A - B)) * (Real.exp α - 1) :=
        mul_pos (sub_pos.mpr hlt) (sub_pos.mpr (Real.one_lt_exp_iff.mpr hα))
      linarith
    linarith

private lemma exists_shared_support_and_sparseGamma_nonneg [Fintype XHat] [Nonempty XHat]
    {G G' : XHat → ℝ} (hG : IsProbDist G) (hA_lt : posExcessSumA G G' < 1) :
    (∃ j : XHat, 0 < G j ∧ 0 < G' j) ∧ 0 ≤ sparseGammaParam G G' := by
  classical
  have hsdiff_pos : 0 < ∑ i ∈ Finset.univ \ posExcessSet G G', G i := by
    have hsplit := Finset.sum_sdiff (f := G) (Finset.subset_univ (posExcessSet G G'))
    have h1 := hG.sum_eq_one
    rw [← posExcessSumA_apply] at hsplit
    linarith
  have hex : ∃ i ∈ Finset.univ \ posExcessSet G G', 0 < G i := by
    by_contra hle
    push Not at hle
    have hsum_le : ∑ i ∈ Finset.univ \ posExcessSet G G', G i ≤ 0 :=
      Finset.sum_nonpos fun i hi ↦ hle i hi
    linarith
  obtain ⟨j, hj_mem, hGj_pos⟩ := hex
  have hj_nmem : j ∉ posExcessSet G G' := (Finset.mem_sdiff.mp hj_mem).2
  rw [mem_posExcessSet, not_lt] at hj_nmem
  have hG'j_pos : 0 < G' j := lt_of_lt_of_le hGj_pos hj_nmem
  refine ⟨⟨j, hGj_pos, hG'j_pos⟩, ?_⟩
  rw [sparseGammaParam_apply]
  refine Real.log_nonneg ?_
  have h1 : (1 : ℝ) ≤ G' j / G j := (one_le_div hGj_pos).mpr hj_nmem
  exact le_trans h1
    (Finset.le_sup' (f := fun i : XHat ↦ G' i / G i) (Finset.mem_univ j))

/-- Specialization of the $\gamma$ comparison bound to the sparsity parameters
$(\mathrm{sparseAlphaParam}, \mathrm{sparseGammaParam}, \mathrm{sparseDeltaParam})$ on the
positive-excess sums $(\tilde{A}, \tilde{B})$. -/
theorem limitCalibratedBeta_posExcess_le_sparseGammaParam [Fintype XHat] [Nonempty XHat]
    {G G' : XHat → ℝ} (hG : IsProbDist G) (hG' : IsProbDist G')
    (hα : 0 < sparseAlphaParam G G') (hA_lt : posExcessSumA G G' < 1) :
    limitCalibratedBeta (sparseAlphaParam G G') (sparseDeltaParam G G')
        (posExcessSumA G G' - posExcessSumB G G') ≤
      sparseGammaParam G G' := by
  classical
  obtain ⟨hpos, hγ0⟩ := exists_shared_support_and_sparseGamma_nonneg hG hA_lt
  have hδ1 : sparseDeltaParam G G' < 1 := by
    have h1 := sparseDeltaParam_le_posExcess_sub hG hG'
    have hB0 : 0 ≤ posExcessSumB G G' := hG'.sum_finset_nonneg (posExcessSet G G')
    linarith
  have hupper :
      posExcessSumA G G' ≤
        Real.exp (sparseAlphaParam G G') * posExcessSumB G G' + sparseDeltaParam G G' :=
    sum_le_exp_sparseAlphaParam_mul_sum_add_sparseDeltaParam hG hG' hpos (posExcessSet G G')
  have hcompl :
      1 - posExcessSumB G G' ≤
        Real.exp (sparseGammaParam G G') * (1 - posExcessSumA G G') + sparseDeltaParam G G' := by
    let C : Finset XHat := Finset.univ \ posExcessSet G G'
    have hC_G : ∑ i ∈ C, G i = 1 - posExcessSumA G G' := by
      have hs := Finset.sum_sdiff (f := G) (Finset.subset_univ (posExcessSet G G'))
      have h1 := hG.sum_eq_one
      rw [← posExcessSumA_apply] at hs
      linarith
    have hC_G' : ∑ i ∈ C, G' i = 1 - posExcessSumB G G' := by
      have hs := Finset.sum_sdiff (f := G') (Finset.subset_univ (posExcessSet G G'))
      have h1 := hG'.sum_eq_one
      rw [← posExcessSumB_apply] at hs
      linarith
    calc
      1 - posExcessSumB G G' = ∑ i ∈ C, G' i := hC_G'.symm
      _ ≤ ∑ i ∈ C, (Real.exp (sparseGammaParam G G') * G i + hatDeltaVec G G' i) :=
        Finset.sum_le_sum fun i _ ↦ le_exp_sparseGammaParam_mul_add_hatDeltaVec (hG.nonneg i) hpos
      _ = Real.exp (sparseGammaParam G G') * (∑ i ∈ C, G i) + ∑ i ∈ C, hatDeltaVec G G' i := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ Real.exp (sparseGammaParam G G') * (1 - posExcessSumA G G') +
            ∑ i : XHat, hatDeltaVec G G' i := by
        rw [hC_G]
        linarith [Finset.sum_le_univ_sum_of_nonneg (s := C)
          fun i ↦ hatDeltaVec_nonneg (G := G) (hG'.nonneg i)]
      _ ≤ Real.exp (sparseGammaParam G G') * (1 - posExcessSumA G G') + sparseDeltaParam G G' := by
        rw [sparseDeltaParam_apply]
        linarith [le_max_right (∑ i : XHat, tildeDeltaVec G G' i) (∑ i : XHat, hatDeltaVec G G' i)]
  exact limitCalibratedBeta_le_gamma hα hγ0 hδ1 hA_lt hupper hcompl

/-- For any exact zero-uncertainty pair of probability distributions $(G, G')$,
`sparseDeltaParam G G' ≤ posExcessSumA G G' - posExcessSumB G G'` ensures that the zero-budget
Dependency Triad parameter `limitCalibratedBeta` is always nonnegative. -/
theorem limitCalibratedBeta_posExcess_nonneg [Fintype XHat] [Nonempty XHat]
    {G G' : XHat → ℝ} (hG : IsProbDist G) (hG' : IsProbDist G')
    (hα : 0 < sparseAlphaParam G G') (hA_lt : posExcessSumA G G' < 1) :
    0 ≤ limitCalibratedBeta (sparseAlphaParam G G') (sparseDeltaParam G G')
      (posExcessSumA G G' - posExcessSumB G G') := by
  obtain ⟨hpos, _⟩ := exists_shared_support_and_sparseGamma_nonneg hG hA_lt
  have hupper := sum_le_exp_sparseAlphaParam_mul_sum_add_sparseDeltaParam hG hG' hpos
    (posExcessSet G G')
  have hden := limitCalibratedBeta_denom_neg hα hA_lt hupper
  exact limitCalibratedBeta_nonneg_of_delta_le_phi hα (sparseDeltaParam_le_posExcess_sub hG hG')
    hden

end ZeroBudgetLimit

/-! ### Dependency Triad $(\alpha, \beta, \delta)$ CPL Formula and Global Upper Bound -/

section DependencyTriadFormula

variable {XHat : Type*}

/-- Piecewise closed-form CPL upper bound characterized by the Dependency Triad
$(\alpha, \beta, \delta)$ at privacy budget $\varepsilon$. -/
@[expose]
noncomputable def dependencyTriadCPL (α β δ ε : ℝ) : ℝ :=
  alphaGammaDeltaCPL α β δ ε

/-- Identification of `dependencyTriadCPL` with `alphaGammaDeltaCPL`. -/
lemma dependencyTriadCPL_def (α β δ ε : ℝ) :
    dependencyTriadCPL α β δ ε = alphaGammaDeltaCPL α β δ ε := rfl

/-- Pointwise piecewise evaluation formula for `dependencyTriadCPL`. -/
@[simp, grind =]
lemma dependencyTriadCPL_apply (α β δ ε : ℝ) :
    dependencyTriadCPL α β δ ε =
      if Real.exp α - 1 - δ * (Real.exp ε - 1) < 0 then
        Real.log (1 + δ * (Real.exp ε - 1))
      else
        Real.log
          ((Real.exp α + δ - Real.exp α * δ - δ * Real.exp ε +
              Real.exp (α + ε) * (-1 + Real.exp β + δ) - 1) /
            (δ * (Real.exp ε - 1) - Real.exp ε +
              Real.exp β * (-1 + Real.exp α + δ + Real.exp ε - δ * Real.exp ε))) := rfl

/-- First branch of `dependencyTriadCPL` when $e^\alpha - 1 - \delta(e^\varepsilon - 1) < 0$. -/
lemma dependencyTriadCPL_of_lt {α β δ ε : ℝ}
    (h : Real.exp α - 1 - δ * (Real.exp ε - 1) < 0) :
    dependencyTriadCPL α β δ ε = Real.log (1 + δ * (Real.exp ε - 1)) :=
  alphaGammaDeltaCPL_of_lt h

/-- Second branch of `dependencyTriadCPL` when $0 \le e^\alpha - 1 - \delta(e^\varepsilon - 1)$. -/
lemma dependencyTriadCPL_of_nonneg {α β δ ε : ℝ}
    (h : 0 ≤ Real.exp α - 1 - δ * (Real.exp ε - 1)) :
    dependencyTriadCPL α β δ ε =
      Real.log
        ((Real.exp α + δ - Real.exp α * δ - δ * Real.exp ε +
            Real.exp (α + ε) * (-1 + Real.exp β + δ) - 1) /
          (δ * (Real.exp ε - 1) - Real.exp ε +
            Real.exp β * (-1 + Real.exp α + δ + Real.exp ε - δ * Real.exp ε))) :=
  alphaGammaDeltaCPL_of_nonneg h

private lemma dependencyTriadCPL_limit_nonneg_branch {α δ φ ε : ℝ}
    (hα : 0 < α) (hδ1 : δ < 1) (hden : 1 + (-1 + φ) * Real.exp α - δ < 0)
    (hbranch : 0 ≤ Real.exp α - 1 - δ * (Real.exp ε - 1)) :
    dependencyTriadCPL α (limitCalibratedBeta α δ φ) δ ε =
      Real.log
        ((Real.exp α * (Real.exp ε - 1) * φ + (Real.exp α - 1 - δ * (Real.exp ε - 1))) /
          ((Real.exp ε - 1) * φ + (Real.exp α - 1 - δ * (Real.exp ε - 1)))) := by
  obtain ⟨hg₀, hαβ₀⟩ := optGPrime_limitCalibratedBeta hα hδ1 hden
  rw [dependencyTriadCPL_def, alphaGammaDeltaCPL_of_nonneg hbranch,
    ← altRep_div_eq_alphaGammaDelta_div hαβ₀.ne', hg₀]
  have hexpα_ne : Real.exp α - 1 ≠ 0 := sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr hα).ne'
  congr 1
  have h1 :
      1 + (Real.exp α * ((φ - δ) / (Real.exp α - 1)) + δ) * (Real.exp ε - 1) =
        (Real.exp α * (Real.exp ε - 1) * φ + (Real.exp α - 1 - δ * (Real.exp ε - 1))) /
          (Real.exp α - 1) := by
    field_simp [hexpα_ne]
    ring
  have h2 :
      1 + (φ - δ) / (Real.exp α - 1) * (Real.exp ε - 1) =
        ((Real.exp ε - 1) * φ + (Real.exp α - 1 - δ * (Real.exp ε - 1))) /
          (Real.exp α - 1) := by
    field_simp [hexpα_ne]
    ring
  rw [h1, h2, div_div_div_cancel_right₀ hexpα_ne]

/-- Global zero-budget upper-bound guarantee for the Dependency Triad CPL formula: under
$\alpha > 0$, $\delta < 1$, $\varphi \ge 0$, negative denominator
$1 + (-1 + \varphi) e^\alpha - \delta < 0$, and subset bounds
$\sum_{i \in S} G_i \le e^\alpha \sum_{i \in S} G'_i + \delta$ and
$\sum_{i \in S} G_i - \sum_{i \in S} G'_i \le \varphi$, the zero-budget calibrated Dependency Triad
formula upper-bounds `pairwiseCPL G G' ε` for every $\varepsilon \ge 0$ (valid for both
$\beta_0 \ge 0$ and $\beta_0 < 0$). -/
theorem pairwiseCPL_le_limit_dependencyTriadCPL [Fintype XHat]
    {G G' : XHat → ℝ} {α δ φ ε : ℝ}
    (hG : IsProbDist G) (hG' : IsProbDist G')
    (hα : 0 < α) (hδ1 : δ < 1) (hφ0 : 0 ≤ φ)
    (hden : 1 + (-1 + φ) * Real.exp α - δ < 0)
    (hupper : ∀ S : Finset XHat, ∑ i ∈ S, G i ≤ Real.exp α * (∑ i ∈ S, G' i) + δ)
    (hphi : ∀ S : Finset XHat, ∑ i ∈ S, G i - ∑ i ∈ S, G' i ≤ φ)
    (hε : 0 ≤ ε) :
    pairwiseCPL G G' ε ≤ dependencyTriadCPL α (limitCalibratedBeta α δ φ) δ ε := by
  let t : ℝ := Real.exp ε - 1
  have ht0 : 0 ≤ t := sub_nonneg.mpr (Real.one_le_exp hε)
  have hexpα_pos : 0 < Real.exp α - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hα)
  by_cases hbranch : Real.exp α - 1 - δ * t < 0
  · rw [dependencyTriadCPL_of_lt hbranch, pairwiseCPL_apply]
    refine Real.log_le_log (maxCplObjective_pos hG hG' ε) ?_
    refine Finset.sup'_le Finset.univ_nonempty _ fun S _ ↦ ?_
    rw [cplObjective_eq_linearFractional hG hG']
    have hB0 : 0 ≤ ∑ i ∈ S, G' i := hG'.sum_finset_nonneg S
    have hdenS : 0 < 1 + t * ∑ i ∈ S, G' i := one_add_exp_sub_one_mul_sum_pos hG' S ε
    rw [div_le_iff₀ hdenS]
    have hslack : 0 ≤ Real.exp α * (∑ i ∈ S, G' i) + δ - ∑ i ∈ S, G i :=
      sub_nonneg.mpr (hupper S)
    have hdiff :
        (1 + δ * t) * (1 + t * ∑ i ∈ S, G' i) - (1 + t * ∑ i ∈ S, G i) =
          t * (Real.exp α * (∑ i ∈ S, G' i) + δ - ∑ i ∈ S, G i) +
            t * (∑ i ∈ S, G' i) * (-(Real.exp α - 1 - δ * t)) := by ring
    linarith [mul_nonneg ht0 hslack,
      mul_nonneg (mul_nonneg ht0 hB0) (neg_pos.mpr hbranch).le]
  · push Not at hbranch
    rw [dependencyTriadCPL_limit_nonneg_branch hα hδ1 hden hbranch]
    rcases hφ0.eq_or_lt with rfl | hφ_pos
    · have hcpl_zero : pairwiseCPL G G' ε = 0 := by
        rw [pairwiseCPL_apply]
        have hmax1 : maxCplObjective G G' ε = 1 := by
          refine le_antisymm ?_ (one_le_max_cplObjective hG hG' ε)
          refine Finset.sup'_le Finset.univ_nonempty _ fun S _ ↦ ?_
          rw [cplObjective_eq_linearFractional hG hG']
          have hdenS : 0 < 1 + t * ∑ i ∈ S, G' i := one_add_exp_sub_one_mul_sum_pos hG' S ε
          rw [div_le_one hdenS]
          have hle := hphi S
          nlinarith
        rw [hmax1, Real.log_one]
      rw [hcpl_zero]
      simp
    · rcases hε.eq_or_lt with rfl | hε_pos
      · have hmax1 : maxCplObjective G G' 0 = 1 := by
          refine le_antisymm ?_ (one_le_max_cplObjective hG hG' 0)
          refine Finset.sup'_le Finset.univ_nonempty _ fun S _ ↦ ?_
          rw [cplObjective_eq_linearFractional hG hG']
          simp
        rw [pairwiseCPL_apply, hmax1, Real.log_one]
        simp
      · have ht_pos : 0 < t := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε_pos)
        let c : ℝ := Real.exp α - 1 - δ * t
        have hc0 : 0 ≤ c := hbranch
        have hDφ_pos : 0 < t * φ + c := by linarith [mul_pos ht_pos hφ_pos]
        have hone_le_rhs : 1 ≤ (Real.exp α * t * φ + c) / (t * φ + c) := by
          rw [one_le_div hDφ_pos]
          have hdiff : (Real.exp α * t * φ + c) - (t * φ + c) = (Real.exp α - 1) * t * φ := by
            ring
          linarith [mul_pos (mul_pos hexpα_pos ht_pos) hφ_pos]
        rw [pairwiseCPL_apply]
        refine Real.log_le_log (maxCplObjective_pos hG hG' ε) ?_
        refine Finset.sup'_le Finset.univ_nonempty _ fun S _ ↦ ?_
        rw [cplObjective_eq_linearFractional hG hG']
        let A_S : ℝ := ∑ i ∈ S, G i
        let B_S : ℝ := ∑ i ∈ S, G' i
        have hdenS : 0 < 1 + t * B_S := one_add_exp_sub_one_mul_sum_pos hG' S ε
        by_cases hAB : A_S ≤ B_S
        · have hle1 : (1 + t * A_S) / (1 + t * B_S) ≤ 1 := by
            rw [div_le_one hdenS]
            nlinarith
          exact le_trans hle1 hone_le_rhs
        · push Not at hAB
          let d : ℝ := A_S - B_S
          have hd_pos : 0 < d := sub_pos.mpr hAB
          have hd_le_φ : d ≤ φ := hphi S
          have hDd_pos : 0 < t * d + c := by linarith [mul_pos ht_pos hd_pos]
          have hbound_B : t * d + c ≤ (Real.exp α - 1) * (1 + t * B_S) := by
            have hup := hupper S
            have hdiff :
                (Real.exp α - 1) * (1 + t * B_S) - (t * d + c) =
                  t * (Real.exp α * B_S + δ - A_S) := by
              dsimp only [d, c]
              ring
            linarith [mul_nonneg ht_pos.le (sub_nonneg.mpr hup)]
          have hstep1 :
              (1 + t * A_S) / (1 + t * B_S) ≤ (Real.exp α * t * d + c) / (t * d + c) := by
            rw [div_le_div_iff₀ hdenS hDd_pos]
            have hdiff :
                (Real.exp α * t * d + c) * (1 + t * B_S) - (1 + t * A_S) * (t * d + c) =
                  t * d * ((Real.exp α - 1) * (1 + t * B_S) - (t * d + c)) := by
              dsimp only [d]
              ring
            linarith [mul_nonneg (mul_pos ht_pos hd_pos).le (sub_nonneg.mpr hbound_B)]
          have hstep2 :
              (Real.exp α * t * d + c) / (t * d + c) ≤
                (Real.exp α * t * φ + c) / (t * φ + c) := by
            change linearFractionalFn (Real.exp α * t) c t c d ≤
              linearFractionalFn (Real.exp α * t) c t c φ
            refine linearFractionalFn_le_of_det_nonneg ?_ (mul_pos hDd_pos hDφ_pos) hd_le_φ
            have hdet : Real.exp α * t * c - t * c = (Real.exp α - 1) * t * c := by ring
            rw [hdet]
            exact mul_nonneg (mul_pos hexpα_pos ht_pos).le hc0
          exact le_trans hstep1 hstep2

/-- Specialization of the global zero-budget Dependency Triad upper bound to the sparsity
parameters $(\mathrm{sparseAlphaParam}, \mathrm{sparseDeltaParam})$ and positive-excess gap
$\tilde{A} - \tilde{B}$ for all $\varepsilon \ge 0$. -/
theorem pairwiseCPL_le_limit_sparse_dependencyTriadCPL [Fintype XHat] [Nonempty XHat]
    {G G' : XHat → ℝ} {ε : ℝ} (hG : IsProbDist G) (hG' : IsProbDist G')
    (hα : 0 < sparseAlphaParam G G') (hA_lt : posExcessSumA G G' < 1) (hε : 0 ≤ ε) :
    pairwiseCPL G G' ε ≤
      dependencyTriadCPL (sparseAlphaParam G G')
        (limitCalibratedBeta (sparseAlphaParam G G') (sparseDeltaParam G G')
          (posExcessSumA G G' - posExcessSumB G G'))
        (sparseDeltaParam G G') ε := by
  obtain ⟨hpos, _⟩ := exists_shared_support_and_sparseGamma_nonneg hG hA_lt
  have hδ1 : sparseDeltaParam G G' < 1 := by
    have h1 := sparseDeltaParam_le_posExcess_sub hG hG'
    have hB0 : 0 ≤ posExcessSumB G G' := hG'.sum_finset_nonneg (posExcessSet G G')
    linarith
  have hφ0 : 0 ≤ posExcessSumA G G' - posExcessSumB G G' :=
    sub_nonneg.mpr (posExcessSumB_le_posExcessSumA G G')
  have hupper := sum_le_exp_sparseAlphaParam_mul_sum_add_sparseDeltaParam hG hG' hpos
  have hden := limitCalibratedBeta_denom_neg hα hA_lt (hupper (posExcessSet G G'))
  exact pairwiseCPL_le_limit_dependencyTriadCPL hG hG' hα hδ1 hφ0 hden hupper
    (sum_sub_le_posExcess_sub G G') hε

end DependencyTriadFormula

/-! ### Monotonicity in $\gamma / \beta$, $\alpha$, and $\delta$ and Supremum Domination -/

section MonotonicityAndComposition

private lemma alphaGammaDelta_denom_eq (α γ δ ε : ℝ) :
    δ * (Real.exp ε - 1) - Real.exp ε +
        Real.exp γ * (-1 + Real.exp α + δ + Real.exp ε - δ * Real.exp ε) =
      (Real.exp (α + γ) - 1) + (Real.exp γ - 1) * (1 - δ) * (Real.exp ε - 1) := by
  rw [Real.exp_add]
  ring

private lemma alphaGammaDelta_num_eq (α γ δ ε : ℝ) :
    Real.exp α + δ - Real.exp α * δ - δ * Real.exp ε +
        Real.exp (α + ε) * (-1 + Real.exp γ + δ) - 1 =
      (Real.exp (α + γ) - 1) +
        (Real.exp α * (Real.exp γ - 1) * (1 - δ) + δ * (Real.exp (α + γ) - 1)) *
          (Real.exp ε - 1) := by
  rw [Real.exp_add α γ, Real.exp_add α ε]
  ring

private lemma alphaGammaDelta_denom_pos {α γ δ ε : ℝ}
    (hα : 0 < α) (hγ : 0 ≤ γ) (hδ1 : δ ≤ 1) (hε : 0 ≤ ε) :
    0 < δ * (Real.exp ε - 1) - Real.exp ε +
      Real.exp γ * (-1 + Real.exp α + δ + Real.exp ε - δ * Real.exp ε) := by
  rw [alphaGammaDelta_denom_eq]
  have h1 : 0 < Real.exp (α + γ) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (add_pos_of_pos_of_nonneg hα hγ))
  have h2 : 0 ≤ (Real.exp γ - 1) * (1 - δ) * (Real.exp ε - 1) :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr (Real.one_le_exp hγ)) (sub_nonneg.mpr hδ1))
      (sub_nonneg.mpr (Real.one_le_exp hε))
  linarith

private lemma alphaGammaDelta_num_pos {α γ δ ε : ℝ}
    (hα : 0 < α) (hγ : 0 ≤ γ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hε : 0 ≤ ε) :
    0 < Real.exp α + δ - Real.exp α * δ - δ * Real.exp ε +
      Real.exp (α + ε) * (-1 + Real.exp γ + δ) - 1 := by
  rw [alphaGammaDelta_num_eq]
  have h1 : 0 < Real.exp (α + γ) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (add_pos_of_pos_of_nonneg hα hγ))
  have h2 : 0 ≤ Real.exp α * (Real.exp γ - 1) * (1 - δ) :=
    mul_nonneg (mul_nonneg (Real.exp_pos α).le (sub_nonneg.mpr (Real.one_le_exp hγ)))
      (sub_nonneg.mpr hδ1)
  have h3 : 0 ≤ δ * (Real.exp (α + γ) - 1) := mul_nonneg hδ0 h1.le
  have h4 : 0 ≤ Real.exp ε - 1 := sub_nonneg.mpr (Real.one_le_exp hε)
  linarith [mul_nonneg (add_nonneg h2 h3) h4]

/-- Exact linear-fractional determinant identity governing monotonicity of `alphaGammaDeltaCPL` in
the lower-level parameter $e^\gamma$. -/
lemma alphaGammaDelta_gamma_det_eq (α δ ε : ℝ) :
    Real.exp (α + ε) * (δ * (Real.exp ε - 1) - Real.exp ε) -
        (-1 + Real.exp α + δ + Real.exp ε - δ * Real.exp ε) *
          (Real.exp α + δ - Real.exp α * δ - δ * Real.exp ε +
            Real.exp (α + ε) * (-1 + δ) - 1) =
      -(Real.exp α - 1) * (Real.exp ε - 1) * (δ - 1) *
        (Real.exp α + δ - Real.exp ε * δ - 1) := by
  rw [Real.exp_add]
  ring

/-- Monotonicity of `alphaGammaDeltaCPL` with respect to $\gamma$: for $\alpha > 0$,
$0 \le \delta \le 1$, $\varepsilon \ge 0$, and $0 \le \gamma_1 \le \gamma_2$,
`alphaGammaDeltaCPL α γ₁ δ ε ≤ alphaGammaDeltaCPL α γ₂ δ ε`. -/
theorem alphaGammaDeltaCPL_mono_gamma {α δ ε γ₁ γ₂ : ℝ}
    (hα : 0 < α) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hε : 0 ≤ ε)
    (hγ₁ : 0 ≤ γ₁) (hγ : γ₁ ≤ γ₂) :
    alphaGammaDeltaCPL α γ₁ δ ε ≤ alphaGammaDeltaCPL α γ₂ δ ε := by
  by_cases hbranch : Real.exp α - 1 - δ * (Real.exp ε - 1) < 0
  · rw [alphaGammaDeltaCPL_of_lt hbranch, alphaGammaDeltaCPL_of_lt hbranch]
  · push Not at hbranch
    have hγ₂ : 0 ≤ γ₂ := le_trans hγ₁ hγ
    rw [alphaGammaDeltaCPL_of_nonneg hbranch, alphaGammaDeltaCPL_of_nonneg hbranch]
    have hd₁ := alphaGammaDelta_denom_pos hα hγ₁ hδ1 hε
    have hd₂ := alphaGammaDelta_denom_pos hα hγ₂ hδ1 hε
    have hn₁ := alphaGammaDelta_num_pos hα hγ₁ hδ0 hδ1 hε
    refine Real.log_le_log (div_pos hn₁ hd₁) ?_
    let a₁ : ℝ := Real.exp (α + ε)
    let b₁ : ℝ := Real.exp α + δ - Real.exp α * δ - δ * Real.exp ε +
      Real.exp (α + ε) * (-1 + δ) - 1
    let a₂ : ℝ := -1 + Real.exp α + δ + Real.exp ε - δ * Real.exp ε
    let b₂ : ℝ := δ * (Real.exp ε - 1) - Real.exp ε
    have hrep : ∀ γ : ℝ,
        (Real.exp α + δ - Real.exp α * δ - δ * Real.exp ε +
            Real.exp (α + ε) * (-1 + Real.exp γ + δ) - 1) /
          (δ * (Real.exp ε - 1) - Real.exp ε +
            Real.exp γ * (-1 + Real.exp α + δ + Real.exp ε - δ * Real.exp ε)) =
        linearFractionalFn a₁ b₁ a₂ b₂ (Real.exp γ) := fun γ ↦ by
      rw [linearFractionalFn_apply]
      congr 1 <;> dsimp only [a₁, b₁, a₂, b₂] <;> ring
    rw [hrep γ₁, hrep γ₂]
    refine linearFractionalFn_le_of_det_nonneg ?_ ?_ (Real.exp_le_exp.mpr hγ)
    · dsimp only [a₁, b₁, a₂, b₂]
      rw [alphaGammaDelta_gamma_det_eq]
      have hfac :
          -(Real.exp α - 1) * (Real.exp ε - 1) * (δ - 1) *
              (Real.exp α + δ - Real.exp ε * δ - 1) =
            (Real.exp α - 1) * (Real.exp ε - 1) * (1 - δ) *
              (Real.exp α - 1 - δ * (Real.exp ε - 1)) := by ring
      rw [hfac]
      exact mul_nonneg
        (mul_nonneg (mul_nonneg (sub_pos.mpr (Real.one_lt_exp_iff.mpr hα)).le
          (sub_nonneg.mpr (Real.one_le_exp hε))) (sub_nonneg.mpr hδ1))
        hbranch
    · have heq₁ : a₂ * Real.exp γ₁ + b₂ =
          δ * (Real.exp ε - 1) - Real.exp ε +
            Real.exp γ₁ * (-1 + Real.exp α + δ + Real.exp ε - δ * Real.exp ε) := by
        dsimp only [a₂, b₂]; ring
      have heq₂ : a₂ * Real.exp γ₂ + b₂ =
          δ * (Real.exp ε - 1) - Real.exp ε +
            Real.exp γ₂ * (-1 + Real.exp α + δ + Real.exp ε - δ * Real.exp ε) := by
        dsimp only [a₂, b₂]; ring
      rw [heq₁, heq₂]
      exact mul_pos hd₁ hd₂

/-- Monotonicity of `dependencyTriadCPL` with respect to $\beta$: for $\alpha > 0$,
$0 \le \delta \le 1$, $\varepsilon \ge 0$, and $0 \le \beta_1 \le \beta_2$,
`dependencyTriadCPL α β₁ δ ε ≤ dependencyTriadCPL α β₂ δ ε`. -/
theorem dependencyTriadCPL_mono_beta {α δ ε β₁ β₂ : ℝ}
    (hα : 0 < α) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hε : 0 ≤ ε)
    (hβ₁ : 0 ≤ β₁) (hβ : β₁ ≤ β₂) :
    dependencyTriadCPL α β₁ δ ε ≤ dependencyTriadCPL α β₂ δ ε :=
  alphaGammaDeltaCPL_mono_gamma hα hδ0 hδ1 hε hβ₁ hβ

/-- Monotonicity of `alphaGammaDeltaCPL` with respect to $\alpha$: for
$0 < \alpha_1 \le \alpha_2$, $\beta \ge 0$, $0 \le \delta \le 1$, and $\varepsilon \ge 0$,
`alphaGammaDeltaCPL α₁ β δ ε ≤ alphaGammaDeltaCPL α₂ β δ ε`. -/
theorem alphaGammaDeltaCPL_mono_alpha {α₁ α₂ β δ ε : ℝ}
    (hα₁ : 0 < α₁) (hα : α₁ ≤ α₂) (hβ : 0 ≤ β) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hε : 0 ≤ ε) :
    alphaGammaDeltaCPL α₁ β δ ε ≤ alphaGammaDeltaCPL α₂ β δ ε := by
  have hα₂ : 0 < α₂ := lt_of_lt_of_le hα₁ hα
  by_cases h1 : Real.exp α₁ - 1 - δ * (Real.exp ε - 1) < 0
  · by_cases h2 : Real.exp α₂ - 1 - δ * (Real.exp ε - 1) < 0
    · rw [alphaGammaDeltaCPL_of_lt h1, alphaGammaDeltaCPL_of_lt h2]
    · push Not at h2
      have hα₂β : 0 < α₂ + β := add_pos_of_pos_of_nonneg hα₂ hβ
      rw [alphaGammaDeltaCPL_of_lt h1, alphaGammaDeltaCPL_of_nonneg h2,
        ← altRep_div_eq_alphaGammaDelta_div hα₂β.ne', ← calibratedAltObj_apply,
        ← calibratedAltObj_zero α₂ δ ε]
      have hg_nonneg : 0 ≤ optGPrime α₂ β δ := by
        rw [optGPrime_apply]
        exact div_nonneg
          (mul_nonneg (sub_nonneg.mpr (Real.one_le_exp hβ)) (sub_nonneg.mpr hδ1))
          (sub_pos.mpr (Real.one_lt_exp_iff.mpr hα₂β)).le
      have h0_pos : 0 < calibratedAltObj α₂ δ ε 0 := by
        rw [calibratedAltObj_zero]
        linarith [mul_nonneg hδ0 (sub_nonneg.mpr (Real.one_le_exp hε))]
      exact Real.log_le_log h0_pos
        (calibratedAltObj_mono_of_nonneg hε h2 le_rfl hg_nonneg)
  · push Not at h1
    have h2 : 0 ≤ Real.exp α₂ - 1 - δ * (Real.exp ε - 1) := by
      linarith [Real.exp_le_exp.mpr hα]
    rw [alphaGammaDeltaCPL_of_nonneg h1, alphaGammaDeltaCPL_of_nonneg h2]
    have hd₁ := alphaGammaDelta_denom_pos hα₁ hβ hδ1 hε
    have hd₂ := alphaGammaDelta_denom_pos hα₂ hβ hδ1 hε
    have hn₁ := alphaGammaDelta_num_pos hα₁ hβ hδ0 hδ1 hε
    refine Real.log_le_log (div_pos hn₁ hd₁) ?_
    let a₁ : ℝ := 1 - δ + Real.exp ε * (-1 + Real.exp β + δ)
    let b₁ : ℝ := δ - δ * Real.exp ε - 1
    let a₂ : ℝ := Real.exp β
    let b₂ : ℝ := δ * (Real.exp ε - 1) - Real.exp ε +
      Real.exp β * (-1 + δ + Real.exp ε - δ * Real.exp ε)
    have hrep : ∀ α : ℝ,
        (Real.exp α + δ - Real.exp α * δ - δ * Real.exp ε +
            Real.exp (α + ε) * (-1 + Real.exp β + δ) - 1) /
          (δ * (Real.exp ε - 1) - Real.exp ε +
            Real.exp β * (-1 + Real.exp α + δ + Real.exp ε - δ * Real.exp ε)) =
        linearFractionalFn a₁ b₁ a₂ b₂ (Real.exp α) := fun α ↦ by
      rw [linearFractionalFn_apply, Real.exp_add]
      congr 1 <;> dsimp only [a₁, b₁, a₂, b₂] <;> ring
    rw [hrep α₁, hrep α₂]
    refine linearFractionalFn_le_of_det_nonneg ?_ ?_ (Real.exp_le_exp.mpr hα)
    · have hdet :
          a₁ * b₂ - a₂ * b₁ =
            (Real.exp β - 1) * (1 - δ) * (Real.exp ε - 1) *
              ((Real.exp β - 1) + (Real.exp β - 1 + δ) * (Real.exp ε - 1)) := by
        dsimp only [a₁, b₁, a₂, b₂]; ring
      rw [hdet]
      have hB : 0 ≤ Real.exp β - 1 := sub_nonneg.mpr (Real.one_le_exp hβ)
      have hE : 0 ≤ Real.exp ε - 1 := sub_nonneg.mpr (Real.one_le_exp hε)
      exact mul_nonneg (mul_nonneg (mul_nonneg hB (sub_nonneg.mpr hδ1)) hE)
        (add_nonneg hB (mul_nonneg (add_nonneg hB hδ0) hE))
    · have heq₁ : a₂ * Real.exp α₁ + b₂ =
          δ * (Real.exp ε - 1) - Real.exp ε +
            Real.exp β * (-1 + Real.exp α₁ + δ + Real.exp ε - δ * Real.exp ε) := by
        dsimp only [a₂, b₂]; ring
      have heq₂ : a₂ * Real.exp α₂ + b₂ =
          δ * (Real.exp ε - 1) - Real.exp ε +
            Real.exp β * (-1 + Real.exp α₂ + δ + Real.exp ε - δ * Real.exp ε) := by
        dsimp only [a₂, b₂]; ring
      rw [heq₁, heq₂]
      exact mul_pos hd₁ hd₂

/-- Monotonicity of `alphaGammaDeltaCPL` with respect to $\delta$: for $\alpha > 0$, $\beta \ge 0$,
$0 \le \delta_1 \le \delta_2 \le 1$, and $\varepsilon \ge 0$,
`alphaGammaDeltaCPL α β δ₁ ε ≤ alphaGammaDeltaCPL α β δ₂ ε`. -/
theorem alphaGammaDeltaCPL_mono_delta {α β δ₁ δ₂ ε : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hδ₁0 : 0 ≤ δ₁) (hδ : δ₁ ≤ δ₂) (hδ₂1 : δ₂ ≤ 1) (hε : 0 ≤ ε) :
    alphaGammaDeltaCPL α β δ₁ ε ≤ alphaGammaDeltaCPL α β δ₂ ε := by
  have hδ₁1 : δ₁ ≤ 1 := le_trans hδ hδ₂1
  have hδ₂0 : 0 ≤ δ₂ := le_trans hδ₁0 hδ
  have hE : 0 ≤ Real.exp ε - 1 := sub_nonneg.mpr (Real.one_le_exp hε)
  by_cases h1 : Real.exp α - 1 - δ₁ * (Real.exp ε - 1) < 0
  · have h2 : Real.exp α - 1 - δ₂ * (Real.exp ε - 1) < 0 := by nlinarith
    rw [alphaGammaDeltaCPL_of_lt h1, alphaGammaDeltaCPL_of_lt h2]
    refine Real.log_le_log (by linarith [mul_nonneg hδ₁0 hE]) ?_
    nlinarith
  · push Not at h1
    by_cases h2 : Real.exp α - 1 - δ₂ * (Real.exp ε - 1) < 0
    · have hαβ : 0 < α + β := add_pos_of_pos_of_nonneg hα hβ
      rw [alphaGammaDeltaCPL_of_nonneg h1, alphaGammaDeltaCPL_of_lt h2,
        ← altRep_div_eq_alphaGammaDelta_div hαβ.ne']
      have hg_nonneg : 0 ≤ optGPrime α β δ₁ := by
        rw [optGPrime_apply]
        exact div_nonneg
          (mul_nonneg (sub_nonneg.mpr (Real.one_le_exp hβ)) (sub_nonneg.mpr hδ₁1))
          (sub_pos.mpr (Real.one_lt_exp_iff.mpr hαβ)).le
      have hden_pos : 0 < 1 + optGPrime α β δ₁ * (Real.exp ε - 1) := by
        linarith [mul_nonneg hg_nonneg hE]
      have hnum_pos : 0 < 1 + (Real.exp α * optGPrime α β δ₁ + δ₁) * (Real.exp ε - 1) := by
        linarith [mul_nonneg (add_nonneg (mul_nonneg (Real.exp_pos α).le hg_nonneg) hδ₁0) hE]
      refine Real.log_le_log (div_pos hnum_pos hden_pos) ?_
      have hle_exp :
          (1 + (Real.exp α * optGPrime α β δ₁ + δ₁) * (Real.exp ε - 1)) /
              (1 + optGPrime α β δ₁ * (Real.exp ε - 1)) ≤
            Real.exp α := by
        rw [div_le_iff₀ hden_pos]
        linarith
      linarith
    · push Not at h2
      rw [alphaGammaDeltaCPL_of_nonneg h1, alphaGammaDeltaCPL_of_nonneg h2]
      have hd₁ := alphaGammaDelta_denom_pos hα hβ hδ₁1 hε
      have hd₂ := alphaGammaDelta_denom_pos hα hβ hδ₂1 hε
      have hn₁ := alphaGammaDelta_num_pos hα hβ hδ₁0 hδ₁1 hε
      refine Real.log_le_log (div_pos hn₁ hd₁) ?_
      let a₁ : ℝ := (Real.exp α - 1) * (Real.exp ε - 1)
      let b₁ : ℝ := Real.exp α - 1 + Real.exp α * Real.exp ε * (Real.exp β - 1)
      let a₂ : ℝ := -(Real.exp β - 1) * (Real.exp ε - 1)
      let b₂ : ℝ := (Real.exp α * Real.exp β - 1) + (Real.exp β - 1) * (Real.exp ε - 1)
      have hrep : ∀ δ : ℝ,
          (Real.exp α + δ - Real.exp α * δ - δ * Real.exp ε +
              Real.exp (α + ε) * (-1 + Real.exp β + δ) - 1) /
            (δ * (Real.exp ε - 1) - Real.exp ε +
              Real.exp β * (-1 + Real.exp α + δ + Real.exp ε - δ * Real.exp ε)) =
          linearFractionalFn a₁ b₁ a₂ b₂ δ := fun δ ↦ by
        rw [linearFractionalFn_apply, Real.exp_add]
        congr 1 <;> dsimp only [a₁, b₁, a₂, b₂] <;> ring
      rw [hrep δ₁, hrep δ₂]
      refine linearFractionalFn_le_of_det_nonneg ?_ ?_ hδ
      · have hdet : a₁ * b₂ - a₂ * b₁ = (Real.exp ε - 1) *
            ((Real.exp α - 1) * b₂ + (Real.exp β - 1) * b₁) := by
          dsimp only [a₁, a₂]; ring
        rw [hdet]
        have hA : 0 < Real.exp α - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hα)
        have hB : 0 ≤ Real.exp β - 1 := sub_nonneg.mpr (Real.one_le_exp hβ)
        have hAB : 0 < Real.exp α * Real.exp β - 1 := by
          rw [← Real.exp_add]
          exact sub_pos.mpr (Real.one_lt_exp_iff.mpr (add_pos_of_pos_of_nonneg hα hβ))
        have hb₁ : 0 ≤ b₁ := by
          dsimp only [b₁]
          linarith [mul_nonneg (mul_pos (Real.exp_pos α) (Real.exp_pos ε)).le hB]
        have hb₂ : 0 ≤ b₂ := by
          dsimp only [b₂]
          linarith [mul_nonneg hB hE]
        exact mul_nonneg hE (add_nonneg (mul_nonneg hA.le hb₂) (mul_nonneg hB hb₁))
      · have heq₁ : a₂ * δ₁ + b₂ =
            δ₁ * (Real.exp ε - 1) - Real.exp ε +
              Real.exp β * (-1 + Real.exp α + δ₁ + Real.exp ε - δ₁ * Real.exp ε) := by
          dsimp only [a₂, b₂]; ring
        have heq₂ : a₂ * δ₂ + b₂ =
            δ₂ * (Real.exp ε - 1) - Real.exp ε +
              Real.exp β * (-1 + Real.exp α + δ₂ + Real.exp ε - δ₂ * Real.exp ε) := by
          dsimp only [a₂, b₂]; ring
        rw [heq₁, heq₂]
        exact mul_pos hd₁ hd₂

/-- Supremum upper-bound property (left component): the componentwise maximum triad
$(\max(\alpha_1, \alpha_2), \max(\beta_1, \beta_2), \max(\delta_1, \delta_2))$ upper-bounds the
first Dependency Triad characterization. -/
theorem dependencyTriadCPL_le_sup_left {α₁ α₂ β₁ β₂ δ₁ δ₂ ε : ℝ}
    (hα₁ : 0 < α₁) (hβ₁ : 0 ≤ β₁) (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂1 : δ₂ ≤ 1)
    (hε : 0 ≤ ε) :
    dependencyTriadCPL α₁ β₁ δ₁ ε ≤
      dependencyTriadCPL (max α₁ α₂) (max β₁ β₂) (max δ₁ δ₂) ε := by
  have hαm : 0 < max α₁ α₂ := lt_of_lt_of_le hα₁ (le_max_left α₁ α₂)
  have hβm : 0 ≤ max β₁ β₂ := le_trans hβ₁ (le_max_left β₁ β₂)
  have hδm1 : max δ₁ δ₂ ≤ 1 := max_le hδ₁1 hδ₂1
  calc
    dependencyTriadCPL α₁ β₁ δ₁ ε
        ≤ dependencyTriadCPL (max α₁ α₂) β₁ δ₁ ε :=
      alphaGammaDeltaCPL_mono_alpha hα₁ (le_max_left α₁ α₂) hβ₁ hδ₁0 hδ₁1 hε
    _ ≤ dependencyTriadCPL (max α₁ α₂) (max β₁ β₂) δ₁ ε :=
      alphaGammaDeltaCPL_mono_gamma hαm hδ₁0 hδ₁1 hε hβ₁ (le_max_left β₁ β₂)
    _ ≤ dependencyTriadCPL (max α₁ α₂) (max β₁ β₂) (max δ₁ δ₂) ε :=
      alphaGammaDeltaCPL_mono_delta hαm hβm hδ₁0 (le_max_left δ₁ δ₂) hδm1 hε

/-- Supremum upper-bound property (right component): the componentwise maximum triad
$(\max(\alpha_1, \alpha_2), \max(\beta_1, \beta_2), \max(\delta_1, \delta_2))$ upper-bounds the
second Dependency Triad characterization. -/
theorem dependencyTriadCPL_le_sup_right {α₁ α₂ β₁ β₂ δ₁ δ₂ ε : ℝ}
    (hα₂ : 0 < α₂) (hβ₂ : 0 ≤ β₂) (hδ₂0 : 0 ≤ δ₂) (hδ₁1 : δ₁ ≤ 1) (hδ₂1 : δ₂ ≤ 1)
    (hε : 0 ≤ ε) :
    dependencyTriadCPL α₂ β₂ δ₂ ε ≤
      dependencyTriadCPL (max α₁ α₂) (max β₁ β₂) (max δ₁ δ₂) ε := by
  rw [max_comm α₁ α₂, max_comm β₁ β₂, max_comm δ₁ δ₂]
  exact dependencyTriadCPL_le_sup_left hα₂ hβ₂ hδ₂0 hδ₂1 hδ₁1 hε

/-- Joint supremum domination for two Dependency Triad characterizations: the componentwise
maximum $(\max(\alpha_1, \alpha_2), \max(\beta_1, \beta_2), \max(\delta_1, \delta_2))$
simultaneously upper-bounds both characterizations. -/
theorem dependencyTriadCPL_sup_bounds {α₁ α₂ β₁ β₂ δ₁ δ₂ ε : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂)
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1) (hε : 0 ≤ ε) :
    dependencyTriadCPL α₁ β₁ δ₁ ε ≤
        dependencyTriadCPL (max α₁ α₂) (max β₁ β₂) (max δ₁ δ₂) ε ∧
      dependencyTriadCPL α₂ β₂ δ₂ ε ≤
        dependencyTriadCPL (max α₁ α₂) (max β₁ β₂) (max δ₁ δ₂) ε :=
  ⟨dependencyTriadCPL_le_sup_left hα₁ hβ₁ hδ₁0 hδ₁1 hδ₂1 hε,
    dependencyTriadCPL_le_sup_right hα₂ hβ₂ hδ₂0 hδ₁1 hδ₂1 hε⟩

/-- Sparse intended-domain non-vacuity witness on `Fin 3`: for $G = (1/4, 1/2, 1/4)$ and
$G' = (0, 1/4, 3/4)$, we have $\alpha = \ln 2$, $\gamma = \ln 3$, $\delta = 1/4$,
$\tilde{A} = 3/4 < 1$, $\tilde{B} = 1/4$, strictly tighter zero-budget limit
$\lim_{\varepsilon_0 \to 0^+} \beta = \ln 2 < \ln 3 = \gamma$, convergence of `calibratedBeta`
to `limitCalibratedBeta`, and the global Dependency Triad upper bound for all
$\varepsilon \ge 0$. -/
theorem exists_nondegenerate_dependency_triad_witness :
    ∃ (G G' : Fin 3 → ℝ),
      IsProbDist G ∧ IsProbDist G' ∧ G ≠ G' ∧
      0 < sparseAlphaParam G G' ∧ 0 < sparseDeltaParam G G' ∧
      posExcessSumA G G' < 1 ∧
      limitCalibratedBeta (sparseAlphaParam G G') (sparseDeltaParam G G')
        (posExcessSumA G G' - posExcessSumB G G') < sparseGammaParam G G' ∧
      Tendsto (fun ε₀ ↦ calibratedBeta (sparseAlphaParam G G') (sparseDeltaParam G G') ε₀
          (pairwiseCPL G G' ε₀))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (limitCalibratedBeta (sparseAlphaParam G G') (sparseDeltaParam G G')
          (posExcessSumA G G' - posExcessSumB G G'))) ∧
      ∀ ε, 0 ≤ ε →
        pairwiseCPL G G' ε ≤
          dependencyTriadCPL (sparseAlphaParam G G')
            (limitCalibratedBeta (sparseAlphaParam G G') (sparseDeltaParam G G')
              (posExcessSumA G G' - posExcessSumB G G'))
            (sparseDeltaParam G G') ε := by
  let G : Fin 3 → ℝ := ![1 / 4, 1 / 2, 1 / 4]
  let G' : Fin 3 → ℝ := ![0, 1 / 4, 3 / 4]
  have hG : IsProbDist G :=
    ⟨fun i ↦ by fin_cases i <;> norm_num [G], by simp [Fin.sum_univ_three, G]; norm_num⟩
  have hG' : IsProbDist G' :=
    ⟨fun i ↦ by fin_cases i <;> norm_num [G'], by simp [Fin.sum_univ_three, G']; norm_num⟩
  have hne : G ≠ G' := fun h ↦ by have h0 := congr_fun h 0; norm_num [G, G'] at h0
  have hα_eq : sparseAlphaParam G G' = Real.log 2 := by
    rw [sparseAlphaParam_apply]
    congr 1
    apply le_antisymm
    · exact Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ by fin_cases i <;> norm_num [G, G']
    · have h1 := Finset.le_sup' (f := fun i : Fin 3 ↦ G i / G' i) (Finset.mem_univ (1 : Fin 3))
      norm_num [G, G'] at h1
      exact h1
  have hγ_eq : sparseGammaParam G G' = Real.log 3 := by
    rw [sparseGammaParam_apply]
    congr 1
    apply le_antisymm
    · exact Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ by fin_cases i <;> norm_num [G, G']
    · have h2 := Finset.le_sup' (f := fun i : Fin 3 ↦ G' i / G i) (Finset.mem_univ (2 : Fin 3))
      norm_num [G, G'] at h2
      exact h2
  have hδ_eq : sparseDeltaParam G G' = 1 / 4 := by
    simp [sparseDeltaParam_apply, Fin.sum_univ_three, tildeDeltaVec_apply, hatDeltaVec_apply, G, G']
  have hset_eq : posExcessSet G G' = ({0, 1} : Finset (Fin 3)) := by
    ext i
    rw [mem_posExcessSet]
    fin_cases i <;> simp [G, G'] <;> norm_num
  have hA_eq : posExcessSumA G G' = 3 / 4 := by
    rw [posExcessSumA_apply, hset_eq]
    norm_num [G]
  have hB_eq : posExcessSumB G G' = 1 / 4 := by
    rw [posExcessSumB_apply, hset_eq]
    norm_num [G']
  have hα : 0 < sparseAlphaParam G G' := by rw [hα_eq]; exact Real.log_pos (by norm_num)
  have hδ_pos : 0 < sparseDeltaParam G G' := by rw [hδ_eq]; norm_num
  have hδ1 : sparseDeltaParam G G' < 1 := by rw [hδ_eq]; norm_num
  have hA_lt : posExcessSumA G G' < 1 := by rw [hA_eq]; norm_num
  have hβ_lt :
      limitCalibratedBeta (sparseAlphaParam G G') (sparseDeltaParam G G')
          (posExcessSumA G G' - posExcessSumB G G') <
        sparseGammaParam G G' := by
    rw [hα_eq, hγ_eq, hδ_eq, hA_eq, hB_eq, limitCalibratedBeta_apply,
      Real.exp_log (by norm_num)]
    have hval :
        (1 + ((3 : ℝ) / 4 - 1 / 4) + 2 * (-1 + 1 / 4) - 2 * (1 / 4)) /
          (1 + (-1 + (3 / 4 - 1 / 4)) * 2 - 1 / 4) = 2 := by norm_num
    rw [hval]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  obtain ⟨hpos, _⟩ := exists_shared_support_and_sparseGamma_nonneg hG hA_lt
  have hupper :=
    sum_le_exp_sparseAlphaParam_mul_sum_add_sparseDeltaParam hG hG' hpos (posExcessSet G G')
  refine ⟨G, G', hG, hG', hne, hα, hδ_pos, hA_lt, hβ_lt, ?_, ?_⟩
  · exact tendsto_calibratedBeta_nhdsWithin_zero hG hG' hα hδ1 hA_lt hupper
  · exact fun ε hε ↦ pairwiseCPL_le_limit_sparse_dependencyTriadCPL hG hG' hα hA_lt hε

end MonotonicityAndComposition

end Papers.arxiv_2608_03737
