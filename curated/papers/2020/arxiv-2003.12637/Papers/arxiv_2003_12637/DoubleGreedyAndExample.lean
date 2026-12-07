module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erfaun Noorani, Yagiz Savas, Alec Koppel,
   John Baras, Ufuk Topcu, Brian M. Sadler, "Collaborative Beamforming Under Localization
   Errors: A Discrete Optimization Approach", arXiv:2003.12637 (v2),
   https://arxiv.org/abs/2003.12637. Original paper copyright (c) 2020-2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2003_12637.GreedyTotalError
public import Papers.arxiv_2003_12637.GreedyOptimality

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Double-Loop Greedy Algorithm, Suboptimality Ratios, and Numerical Examples

This module formalizes Algorithm 2 (Double-Loop-Greedy, DLG) from Section V-C, the suboptimality
ratio guarantees for Greedy and DLG from Section VI, the four-agent numerical counterexample
(Section V-B and Figure 2), and a supplemental five-agent threshold-sensitivity example from
`arXiv:2003.12637v2` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2003_12637.reverseGreedySelect`, `Papers.arxiv_2003_12637.dlgSelect`,
  `Papers.arxiv_2003_12637.dlgSelect_feasible`,
  `Papers.arxiv_2003_12637.varianceGainClosedForm_dlgSelect_le_greedySelect`,
  `Papers.arxiv_2003_12637.varianceGainClosedForm_dlgSelect_le_reverseGreedySelect`,
  `Papers.arxiv_2003_12637.dlgSelect_isOptimalGainSelection_of_two_feasible`,
  `Papers.arxiv_2003_12637.dlgSelect_isOptimalGainSelection_of_le_log_nine_div_four`,
  `Papers.arxiv_2003_12637.dlgSelect_isOptimalStochasticSelection_of_two_feasible`,
  `Papers.arxiv_2003_12637.dlgSelect_isOptimalStochasticSelection_of_le_log_nine_div_four`:
  Algorithm 2 (DLG) definition, feasibility, variance dominance over Greedy and reverse Greedy,
  and closed-form and 3D Gaussian stochastic Problem 1 optimality under both repaired Theorem 1
  conditions.
- `Papers.arxiv_2003_12637.suboptimalityRatio_greedySelect_ge_one`,
  `Papers.arxiv_2003_12637.suboptimalityRatio_dlgSelect_ge_one`: suboptimality ratio lower
  bounds $\mathrm{SR} \ge 1$ for Greedy and DLG.
- `Papers.arxiv_2003_12637.dlgSelect_tie_not_isOptimalTotalErrorSelection`: $N = 2$ tie-breaking
  counterexample showing that DLG may fail `IsOptimalTotalErrorSelection` under both Theorem 1
  conditions, addressing the cross-reference to Equations (11a)–(11b) at
  `main_results_conf.tex:126`.
- `Papers.arxiv_2003_12637.exampleOne_expectedGain_pair_bounds`,
  `Papers.arxiv_2003_12637.exampleOne_threeSubsets_props`,
  `Papers.arxiv_2003_12637.exampleOne_greedy_suboptimal_and_dlg_optimal`: Section V-B numerical
  example (Figure 2) on four agents showing Greedy selects $\{0, 1, 2\}$ suboptimally while DLG
  selects the unique Problem 1 optimum $\{1, 2, 3\}$.
- `Papers.arxiv_2003_12637.simExample_optimal_low_threshold`,
  `Papers.arxiv_2003_12637.simExample_optimal_high_threshold`: supplemental five-agent
  threshold-sensitivity example showing the unique Problem 1 optimum shifts from $\{0, 1\}$ at
  $\Gamma = 2.4$ to $\{2, 3, 4\}$ at $\Gamma = 2.5$.

## Source correspondence

- `main_results_conf.tex` (Section V-C, Algorithm 2, lines 101–127): Algorithm 2 (`dlgSelect`)
  and its optimality properties.
- `main_results_conf.tex` (Section V-B, Figure 2, lines 82–95) and
  `numerical_counterexample.tex`: four-agent numerical example.
- `simulations_conf.tex` (Section VI-A, lines 13–17): suboptimality ratio lower bounds.

## Formalization Notes

In `main_results_conf.tex:126` (`arXiv:2003.12637v2`), the paragraph on DLG optimality cites
Equations (11a)–(11b) (minimum total effective error variance) rather than Problem 1
(Equations (5a)–(5b), minimum variance). When Algorithm 2 breaks a variance tie in favor of the
reverse-order subset $\mathcal{S}_2$, DLG remains globally optimal for Problem 1 while failing
`IsOptimalTotalErrorSelection`, as witnessed by `dlgSelect_tie_not_isOptimalTotalErrorSelection`.
See `README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2003_12637

open Real
open scoped BigOperators

/-! ### 1. Algorithm 2 (Double-Loop-Greedy) and Suboptimality Ratios -/

/-- Reverse-order greedy prefix selection: adds agents along the reversed ordering
$\sigma \circ \mathrm{revPerm}$ (from largest error to smallest) until the expected gain meets
$\Gamma$. -/
noncomputable def reverseGreedySelect {N : ℕ} {ι : Type*} [DecidableEq ι]
    (σ : Fin N ≃ ι) (γ : ι → ℝ) (Γ : ℝ) : Finset ι :=
  greedySelect (Fin.revPerm.trans σ) γ Γ

/-- Definitional formula for `reverseGreedySelect`. -/
theorem reverseGreedySelect_def {N : ℕ} {ι : Type*} [DecidableEq ι]
    (σ : Fin N ≃ ι) (γ : ι → ℝ) (Γ : ℝ) :
    reverseGreedySelect σ γ Γ = greedySelect (Fin.revPerm.trans σ) γ Γ := by
  rfl

/-- Pointwise evaluation of `reverseGreedySelect`. -/
@[simp]
theorem reverseGreedySelect_apply {N : ℕ} {ι : Type*} [DecidableEq ι]
    (σ : Fin N ≃ ι) (γ : ι → ℝ) (Γ : ℝ) :
    reverseGreedySelect σ γ Γ = greedySelect (Fin.revPerm.trans σ) γ Γ := by
  rfl

/-- Algorithm 2 (Double-Loop-Greedy, DLG): runs both `greedySelect` and `reverseGreedySelect`
and returns whichever achieves strictly smaller gain variance, breaking ties in favor of
`reverseGreedySelect`. -/
noncomputable def dlgSelect {N : ℕ} {ι : Type*} [DecidableEq ι]
    (σ : Fin N ≃ ι) (γ : ι → ℝ) (Γ : ℝ) : Finset ι :=
  let S₁ := greedySelect σ γ Γ
  let S₂ := reverseGreedySelect σ γ Γ
  if varianceGainClosedForm γ S₁ < varianceGainClosedForm γ S₂ then S₁ else S₂

/-- Definitional formula for `dlgSelect`. -/
theorem dlgSelect_def {N : ℕ} {ι : Type*} [DecidableEq ι]
    (σ : Fin N ≃ ι) (γ : ι → ℝ) (Γ : ℝ) :
    dlgSelect σ γ Γ =
      let S₁ := greedySelect σ γ Γ
      let S₂ := reverseGreedySelect σ γ Γ
      if varianceGainClosedForm γ S₁ < varianceGainClosedForm γ S₂ then S₁ else S₂ := by
  rfl

/-- Pointwise evaluation of `dlgSelect`. -/
@[simp]
theorem dlgSelect_apply {N : ℕ} {ι : Type*} [DecidableEq ι]
    (σ : Fin N ≃ ι) (γ : ι → ℝ) (Γ : ℝ) :
    dlgSelect σ γ Γ =
      if varianceGainClosedForm γ (greedySelect σ γ Γ) <
          varianceGainClosedForm γ (greedySelect (Fin.revPerm.trans σ) γ Γ)
      then greedySelect σ γ Γ
      else greedySelect (Fin.revPerm.trans σ) γ Γ := by
  rfl

/-- Whenever the grand coalition is feasible, `dlgSelect σ γ Γ` satisfies the expected
beamforming gain constraint $\mathbb{E}[\overline{G}(S)] \ge \Gamma$. -/
theorem dlgSelect_feasible {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Fin N ≃ ι) (γ : ι → ℝ) {Γ : ℝ}
    (hfeas : Γ ≤ expectedGainClosedForm γ Finset.univ) :
    Γ ≤ expectedGainClosedForm γ (dlgSelect σ γ Γ) := by
  rw [dlgSelect_apply]
  split_ifs
  · exact greedySelect_feasible σ γ hfeas
  · exact greedySelect_feasible (Fin.revPerm.trans σ) γ hfeas

/-- Unconditionally, the variance of `dlgSelect σ γ Γ` is at most that of `greedySelect σ γ Γ`. -/
theorem varianceGainClosedForm_dlgSelect_le_greedySelect {N : ℕ} {ι : Type*}
    [DecidableEq ι] (σ : Fin N ≃ ι) (γ : ι → ℝ) (Γ : ℝ) :
    varianceGainClosedForm γ (dlgSelect σ γ Γ) ≤
      varianceGainClosedForm γ (greedySelect σ γ Γ) := by
  rw [dlgSelect_apply]
  split_ifs with h
  · exact le_rfl
  · exact le_of_not_gt h

/-- Unconditionally, the variance of `dlgSelect σ γ Γ` is at most that of
`reverseGreedySelect σ γ Γ`. -/
theorem varianceGainClosedForm_dlgSelect_le_reverseGreedySelect {N : ℕ} {ι : Type*}
    [DecidableEq ι] (σ : Fin N ≃ ι) (γ : ι → ℝ) (Γ : ℝ) :
    varianceGainClosedForm γ (dlgSelect σ γ Γ) ≤
      varianceGainClosedForm γ (reverseGreedySelect σ γ Γ) := by
  rw [dlgSelect_apply, reverseGreedySelect_def]
  split_ifs with h
  · exact h.le
  · exact le_rfl

/-- Theorem 1 (bullet 1) for Algorithm 2: under two-agent feasibility, `dlgSelect σ γ Γ` is a
global solution to Problem 1. -/
theorem dlgSelect_isOptimalGainSelection_of_two_feasible {N : ℕ} {ι : Type*}
    [DecidableEq ι] (hN : 2 ≤ N) (σ : Fin N ≃ ι) {γ : ι → ℝ}
    (hγ : ∀ i, 0 ≤ γ i) (hmono : Monotone (γ ∘ σ)) {Γ : ℝ}
    (hΓ : Γ ≤ expectedGainClosedForm γ ({σ ⟨0, by omega⟩, σ ⟨1, by omega⟩})) :
    IsOptimalGainSelection γ Γ (dlgSelect σ γ Γ) := by
  have : Fintype ι := Fintype.ofEquiv (Fin N) σ
  have hfeas := hΓ.trans (expectedGainClosedForm_mono γ (Finset.subset_univ _))
  have hopt := isOptimalGainSelection_iff.mp
    (greedySelect_isOptimalGainSelection_of_two_feasible hN σ hγ hmono hΓ)
  exact isOptimalGainSelection_iff.mpr ⟨dlgSelect_feasible σ γ hfeas, fun S hS ↦
    (varianceGainClosedForm_dlgSelect_le_greedySelect σ γ Γ).trans (hopt.2 S hS)⟩

/-- Repaired Theorem 1 (bullet 2) for Algorithm 2: when $0 \le \gamma_i \le \log(9/4)$ for all
$i$, `dlgSelect σ γ Γ` is a global solution to Problem 1. -/
theorem dlgSelect_isOptimalGainSelection_of_le_log_nine_div_four {N : ℕ}
    {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : Fin N ≃ ι) {γ : ι → ℝ}
    (hγ : ∀ i, 0 ≤ γ i ∧ γ i ≤ Real.log (9 / 4)) (hmono : Monotone (γ ∘ σ))
    {Γ : ℝ} (hfeas : Γ ≤ expectedGainClosedForm γ Finset.univ) :
    IsOptimalGainSelection γ Γ (dlgSelect σ γ Γ) := by
  have hopt := isOptimalGainSelection_iff.mp
    (greedySelect_isOptimalGainSelection_of_le_log_nine_div_four σ hγ hmono hfeas)
  exact isOptimalGainSelection_iff.mpr ⟨dlgSelect_feasible σ γ hfeas, fun S hS ↦
    (varianceGainClosedForm_dlgSelect_le_greedySelect σ γ Γ).trans (hopt.2 S hS)⟩

open MeasureTheory ProbabilityTheory in
/-- End-to-end 3D Gaussian stochastic Problem 1 optimality for Algorithm 2 (`dlgSelect`) under
the Theorem 1 bullet 1 two-agent feasibility condition. -/
theorem dlgSelect_isOptimalStochasticSelection_of_two_feasible {Ω : Type*}
    [MeasurableSpace Ω] {N : ℕ} {ι : Type*} [DecidableEq ι]
    {P : Measure Ω} {r : ι → Ω → EuclideanSpace ℝ (Fin 3)}
    {μ : ι → EuclideanSpace ℝ (Fin 3)} {covMat : ι → Matrix (Fin 3) (Fin 3) ℝ}
    {r_c : EuclideanSpace ℝ (Fin 3)} {lam_c : ℝ} (η : ι → ℝ)
    (hN : 2 ≤ N) (σ : Fin N ≃ ι)
    (hr : ∀ i, HasLaw (r i) (multivariateGaussian (μ i) (covMat i)) P)
    (hind : iIndepFun r P) (hcov : ∀ i, (covMat i).PosSemidef)
    (hrc : r_c ≠ 0) (hlam : lam_c ≠ 0)
    (hmono : Monotone ((fun i ↦ effectiveError r_c lam_c (covMat i)) ∘ σ)) {Γ : ℝ}
    (hΓ : Γ ≤ ∫ ω, nominalBeamformingGain ({σ ⟨0, by omega⟩, σ ⟨1, by omega⟩})
      (fun i ↦ unwrappedPhaseMean r_c lam_c (μ i))
      (fun i ω ↦ phaseOffset r_c lam_c (r i ω)) η ω ∂P) :
    IsOptimalStochasticSelection P (fun i ↦ unwrappedPhaseMean r_c lam_c (μ i))
      (fun i ω ↦ phaseOffset r_c lam_c (r i ω)) η Γ
      (dlgSelect σ (fun i ↦ effectiveError r_c lam_c (covMat i)) Γ) := by
  rw [isOptimalStochasticSelection_iff_isOptimalGainSelection hr hind hcov hrc hlam]
  rw [integral_nominalBeamformingGain_eq η _ hr hind hcov hrc hlam] at hΓ
  exact dlgSelect_isOptimalGainSelection_of_two_feasible hN σ
    (fun i ↦ effectiveError_nonneg r_c lam_c (hcov i)) hmono hΓ

open MeasureTheory ProbabilityTheory in
/-- End-to-end 3D Gaussian stochastic Problem 1 optimality for Algorithm 2 (`dlgSelect`) under
the sharp Theorem 1 bullet 2 condition $\gamma_i \le \log(9/4)$. -/
theorem dlgSelect_isOptimalStochasticSelection_of_le_log_nine_div_four {Ω : Type*}
    [MeasurableSpace Ω] {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} {r : ι → Ω → EuclideanSpace ℝ (Fin 3)}
    {μ : ι → EuclideanSpace ℝ (Fin 3)} {covMat : ι → Matrix (Fin 3) (Fin 3) ℝ}
    {r_c : EuclideanSpace ℝ (Fin 3)} {lam_c : ℝ} (η : ι → ℝ) (σ : Fin N ≃ ι)
    (hr : ∀ i, HasLaw (r i) (multivariateGaussian (μ i) (covMat i)) P)
    (hind : iIndepFun r P) (hcov : ∀ i, (covMat i).PosSemidef)
    (hrc : r_c ≠ 0) (hlam : lam_c ≠ 0)
    (hlog : ∀ i, effectiveError r_c lam_c (covMat i) ≤ Real.log (9 / 4))
    (hmono : Monotone ((fun i ↦ effectiveError r_c lam_c (covMat i)) ∘ σ)) {Γ : ℝ}
    (hfeas : Γ ≤ ∫ ω, nominalBeamformingGain Finset.univ
      (fun i ↦ unwrappedPhaseMean r_c lam_c (μ i))
      (fun i ω ↦ phaseOffset r_c lam_c (r i ω)) η ω ∂P) :
    IsOptimalStochasticSelection P (fun i ↦ unwrappedPhaseMean r_c lam_c (μ i))
      (fun i ω ↦ phaseOffset r_c lam_c (r i ω)) η Γ
      (dlgSelect σ (fun i ↦ effectiveError r_c lam_c (covMat i)) Γ) := by
  rw [isOptimalStochasticSelection_iff_isOptimalGainSelection hr hind hcov hrc hlam]
  rw [integral_nominalBeamformingGain_eq η Finset.univ hr hind hcov hrc hlam] at hfeas
  exact dlgSelect_isOptimalGainSelection_of_le_log_nine_div_four σ
    (fun i ↦ ⟨effectiveError_nonneg r_c lam_c (hcov i), hlog i⟩) hmono hfeas

/-- **Suboptimality ratio of Algorithm 1 (Greedy) (`simulations_conf.tex:13-17`)**: for any
feasible instance with positive optimal gain variance,
`suboptimalityRatio γ (greedySelect σ γ Γ) S_star` is at least $1$. -/
theorem suboptimalityRatio_greedySelect_ge_one {N : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] (σ : Fin N ≃ ι) {γ : ι → ℝ} {Γ : ℝ} {S_star : Finset ι}
    (hfeas : Γ ≤ expectedGainClosedForm γ Finset.univ)
    (hopt : IsOptimalGainSelection γ Γ S_star)
    (hvar : 0 < varianceGainClosedForm γ S_star) :
    1 ≤ suboptimalityRatio γ (greedySelect σ γ Γ) S_star := by
  rw [suboptimalityRatio_apply, one_le_div hvar]
  exact (isOptimalGainSelection_iff.mp hopt).2 _ (greedySelect_feasible σ γ hfeas)

/-- **Suboptimality ratio of Algorithm 2 (DLG) (`simulations_conf.tex:13-17`)**: for any feasible
instance with positive optimal gain variance, `suboptimalityRatio γ (dlgSelect σ γ Γ) S_star`
is at least $1$. -/
theorem suboptimalityRatio_dlgSelect_ge_one {N : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] (σ : Fin N ≃ ι) {γ : ι → ℝ} {Γ : ℝ} {S_star : Finset ι}
    (hfeas : Γ ≤ expectedGainClosedForm γ Finset.univ)
    (hopt : IsOptimalGainSelection γ Γ S_star)
    (hvar : 0 < varianceGainClosedForm γ S_star) :
    1 ≤ suboptimalityRatio γ (dlgSelect σ γ Γ) S_star := by
  rw [suboptimalityRatio_apply, one_le_div hvar]
  exact (isOptimalGainSelection_iff.mp hopt).2 _ (dlgSelect_feasible σ γ hfeas)

/-! ### 2. Exponential Bounds and Closed-Form Pair/Triple Helpers -/

private lemma exp_bound_interval {x lo hi : ℝ} {n : ℕ} (hx : |x| ≤ 1) (hn : 0 < n)
    (hlo : lo < (∑ m ∈ Finset.range n, x ^ m / (m.factorial : ℝ)) -
      |x| ^ n * ((n + 1 : ℝ) / (n.factorial * n)))
    (hhi : (∑ m ∈ Finset.range n, x ^ m / (m.factorial : ℝ)) +
      |x| ^ n * ((n + 1 : ℝ) / (n.factorial * n)) < hi) :
    lo < Real.exp x ∧ Real.exp x < hi := by
  have h := Real.exp_bound (x := x) (n := n) hx hn
  rw [Nat.cast_succ, abs_le] at h
  exact ⟨by linarith, by linarith⟩

private lemma exp_neg_one_fifth_bounds :
    (818 : ℝ) / 1000 < Real.exp (-1 / 5) ∧ Real.exp (-1 / 5) < 819 / 1000 := by
  refine exp_bound_interval (x := -1 / 5) (n := 5) (by norm_num) (by decide) ?_ ?_ <;>
    norm_num [Finset.sum_range_succ, Nat.factorial]

private lemma exp_neg_three_tenths_bounds :
    (740 : ℝ) / 1000 < Real.exp (-3 / 10) ∧ Real.exp (-3 / 10) < 741 / 1000 := by
  refine exp_bound_interval (x := -3 / 10) (n := 5) (by norm_num) (by decide) ?_ ?_ <;>
    norm_num [Finset.sum_range_succ, Nat.factorial]

private lemma exp_neg_half_tight_bounds :
    (60652 : ℝ) / 100000 < Real.exp (-1 / 2) ∧ Real.exp (-1 / 2) < 60654 / 100000 := by
  refine exp_bound_interval (x := -1 / 2) (n := 7) (by norm_num) (by decide) ?_ ?_ <;>
    norm_num [Finset.sum_range_succ, Nat.factorial]

private lemma exp_neg_half_pow_bounds {k : ℕ} (hk : k ≠ 0) {lo hi : ℝ}
    (hlo : lo < ((60652 : ℝ) / 100000) ^ k) (hhi : ((60654 : ℝ) / 100000) ^ k < hi) :
    lo < Real.exp (-(k : ℝ) / 2) ∧ Real.exp (-(k : ℝ) / 2) < hi := by
  rcases exp_neg_half_tight_bounds with ⟨ha, hb⟩
  rw [show -(k : ℝ) / 2 = (k : ℝ) * (-1 / 2) by ring, Real.exp_nat_mul]
  exact ⟨hlo.trans (pow_lt_pow_left₀ ha (by norm_num) hk),
    (pow_lt_pow_left₀ hb (Real.exp_pos _).le hk).trans hhi⟩

private lemma exp_neg_three_halves_bounds :
    (223 : ℝ) / 1000 < Real.exp (-3 / 2) ∧ Real.exp (-3 / 2) < 224 / 1000 := by
  simpa [show -((3 : ℕ) : ℝ) / 2 = -3 / 2 by norm_num] using
    exp_neg_half_pow_bounds (k := 3) (by decide) (by norm_num) (by norm_num)

private lemma exp_neg_five_halves_bounds :
    (82 : ℝ) / 1000 < Real.exp (-5 / 2) ∧ Real.exp (-5 / 2) < 83 / 1000 := by
  simpa [show -((5 : ℕ) : ℝ) / 2 = -5 / 2 by norm_num] using
    exp_neg_half_pow_bounds (k := 5) (by decide) (by norm_num) (by norm_num)

private lemma exp_neg_one_bounds :
    (1 : ℝ) / 3 < Real.exp (-1) ∧ Real.exp (-1) < 2 / 5 := by
  have hlo : (5 : ℝ) / 2 < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hhi : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  rw [Real.exp_neg]
  exact ⟨(lt_inv_comm₀ (by norm_num) (Real.exp_pos 1)).mpr (by linarith),
    (inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)).mpr (by linarith)⟩

private lemma exp_neg_nat_lt_pow {k : ℕ} (hk : k ≠ 0) :
    Real.exp (-(k : ℝ)) < (2 / 5 : ℝ) ^ k := by
  rw [show -(k : ℝ) = (k : ℝ) * (-1) by ring, Real.exp_nat_mul]
  exact pow_lt_pow_left₀ exp_neg_one_bounds.2 (Real.exp_pos _).le hk

private lemma pair_erase_eq {ι : Type*} [DecidableEq ι] {a b : ι} (hab : a ≠ b) :
    ({a, b} : Finset ι).erase a = {b} ∧ ({a, b} : Finset ι).erase b = {a} := by
  refine ⟨Finset.erase_insert (Finset.notMem_singleton.mpr hab), ?_⟩
  rw [Finset.pair_comm]; exact Finset.erase_insert (Finset.notMem_singleton.mpr hab.symm)

private lemma expectedGainClosedForm_pair {ι : Type*} [DecidableEq ι] (γ : ι → ℝ)
    {a b : ι} (hab : a ≠ b) :
    expectedGainClosedForm γ {a, b} = 2 + 2 * Real.exp (-(γ a + γ b) / 2) := by
  obtain ⟨ha, hb⟩ := pair_erase_eq hab
  rw [expectedGainClosedForm_def, Finset.card_pair hab, Finset.sum_pair hab, ha, hb,
    Finset.sum_singleton, Finset.sum_singleton, sqrt_exp_neg_mul, sqrt_exp_neg_mul,
    ← Real.exp_add, ← Real.exp_add,
    show -γ a / 2 + -γ b / 2 = -(γ a + γ b) / 2 by ring,
    show -γ b / 2 + -γ a / 2 = -(γ a + γ b) / 2 by ring]
  norm_num; ring

private lemma varianceGainClosedForm_pair {ι : Type*} [DecidableEq ι] (γ : ι → ℝ)
    {a b : ι} (hab : a ≠ b) :
    varianceGainClosedForm γ {a, b} = 2 * (1 - Real.exp (-(γ a + γ b))) ^ 2 := by
  obtain ⟨ha, hb⟩ := pair_erase_eq hab
  rw [varianceGainClosedForm_def, Finset.sum_pair hab, Finset.sum_pair hab, ha, hb]
  simp only [Finset.sum_singleton, Finset.erase_singleton, Finset.sum_empty, ← Real.exp_add]
  rw [show -γ a + -γ b = -(γ a + γ b) by ring, show -γ b + -γ a = -(γ a + γ b) by ring]
  ring

private def var3 (a b c : ℝ) : ℝ :=
  2 * ((1 - a ^ 2 * b ^ 2) ^ 2 + (1 - a ^ 2 * c ^ 2) ^ 2 + (1 - b ^ 2 * c ^ 2) ^ 2) +
    4 * ((1 - a ^ 2) ^ 2 * (b * c) + (1 - b ^ 2) ^ 2 * (a * c) + (1 - c ^ 2) ^ 2 * (a * b))

private def var3Bound (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) : ℝ :=
  2 * ((1 - a₁ ^ 2 * b₁ ^ 2) ^ 2 + (1 - a₁ ^ 2 * c₁ ^ 2) ^ 2 + (1 - b₁ ^ 2 * c₁ ^ 2) ^ 2) +
    4 * ((1 - a₁ ^ 2) ^ 2 * (b₂ * c₂) + (1 - b₁ ^ 2) ^ 2 * (a₂ * c₂) +
      (1 - c₁ ^ 2) ^ 2 * (a₂ * b₂))

private lemma sq_one_sub_mul_sq_anti {x₁ x₂ y₁ y₂ : ℝ}
    (hx1 : 0 ≤ x₁) (hx12 : x₁ ≤ x₂) (hx2 : x₂ ≤ 1)
    (hy1 : 0 ≤ y₁) (hy12 : y₁ ≤ y₂) (hy2 : y₂ ≤ 1) :
    (1 - x₂ ^ 2 * y₂ ^ 2) ^ 2 ≤ (1 - x₁ ^ 2 * y₁ ^ 2) ^ 2 := by
  have hxy : x₁ ^ 2 * y₁ ^ 2 ≤ x₂ ^ 2 * y₂ ^ 2 :=
    mul_le_mul (by nlinarith) (by nlinarith) (sq_nonneg _) (sq_nonneg _)
  have hxy1 : x₂ ^ 2 * y₂ ^ 2 ≤ 1 := by
    have : x₂ ^ 2 ≤ 1 := by nlinarith
    have : y₂ ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg x₂, sq_nonneg y₂]
  have hxy0 : 0 ≤ x₁ ^ 2 * y₁ ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  nlinarith

private lemma sq_one_sub_mul_mono {x₁ x₂ y₁ y₂ z₁ z₂ : ℝ}
    (hx1 : 0 ≤ x₁) (hx12 : x₁ ≤ x₂) (hx2 : x₂ ≤ 1)
    (hy1 : 0 ≤ y₁) (hy12 : y₁ ≤ y₂) (hz1 : 0 ≤ z₁) (hz12 : z₁ ≤ z₂) :
    (1 - x₂ ^ 2) ^ 2 * (y₁ * z₁) ≤ (1 - x₁ ^ 2) ^ 2 * (y₂ * z₂) := by
  have hsq : (1 - x₂ ^ 2) ^ 2 ≤ (1 - x₁ ^ 2) ^ 2 := by
    have : x₁ ^ 2 ≤ x₂ ^ 2 := by nlinarith
    have : x₂ ^ 2 ≤ 1 := by nlinarith
    nlinarith
  exact mul_le_mul hsq (mul_le_mul hy12 hz12 hz1 (by linarith)) (mul_nonneg hy1 hz1) (sq_nonneg _)

private lemma var3_le_var3Bound {a b c a₁ a₂ b₁ b₂ c₁ c₂ : ℝ}
    (ha0 : 0 ≤ a₁) (ha1 : a₁ ≤ a) (ha2 : a ≤ a₂) (ha3 : a₂ ≤ 1)
    (hb0 : 0 ≤ b₁) (hb1 : b₁ ≤ b) (hb2 : b ≤ b₂) (hb3 : b₂ ≤ 1)
    (hc0 : 0 ≤ c₁) (hc1 : c₁ ≤ c) (hc2 : c ≤ c₂) (hc3 : c₂ ≤ 1) :
    var3 a b c ≤ var3Bound a₁ b₁ c₁ a₂ b₂ c₂ := by
  dsimp [var3, var3Bound]
  linarith [sq_one_sub_mul_sq_anti ha0 ha1 (ha2.trans ha3) hb0 hb1 (hb2.trans hb3),
    sq_one_sub_mul_sq_anti ha0 ha1 (ha2.trans ha3) hc0 hc1 (hc2.trans hc3),
    sq_one_sub_mul_sq_anti hb0 hb1 (hb2.trans hb3) hc0 hc1 (hc2.trans hc3),
    sq_one_sub_mul_mono ha0 ha1 (ha2.trans ha3) (hb0.trans hb1) hb2 (hc0.trans hc1) hc2,
    sq_one_sub_mul_mono hb0 hb1 (hb2.trans hb3) (ha0.trans ha1) ha2 (hc0.trans hc1) hc2,
    sq_one_sub_mul_mono hc0 hc1 (hc2.trans hc3) (ha0.trans ha1) ha2 (hb0.trans hb1) hb2]

private lemma var3Bound_le_var3 {a b c a₁ a₂ b₁ b₂ c₁ c₂ : ℝ}
    (ha0 : 0 ≤ a₁) (ha1 : a₁ ≤ a) (ha2 : a ≤ a₂) (ha3 : a₂ ≤ 1)
    (hb0 : 0 ≤ b₁) (hb1 : b₁ ≤ b) (hb2 : b ≤ b₂) (hb3 : b₂ ≤ 1)
    (hc0 : 0 ≤ c₁) (hc1 : c₁ ≤ c) (hc2 : c ≤ c₂) (hc3 : c₂ ≤ 1) :
    var3Bound a₂ b₂ c₂ a₁ b₁ c₁ ≤ var3 a b c := by
  dsimp [var3, var3Bound]
  linarith [sq_one_sub_mul_sq_anti (ha0.trans ha1) ha2 ha3 (hb0.trans hb1) hb2 hb3,
    sq_one_sub_mul_sq_anti (ha0.trans ha1) ha2 ha3 (hc0.trans hc1) hc2 hc3,
    sq_one_sub_mul_sq_anti (hb0.trans hb1) hb2 hb3 (hc0.trans hc1) hc2 hc3,
    sq_one_sub_mul_mono (ha0.trans ha1) ha2 ha3 hb0 hb1 hc0 hc1,
    sq_one_sub_mul_mono (hb0.trans hb1) hb2 hb3 ha0 ha1 hc0 hc1,
    sq_one_sub_mul_mono (hc0.trans hc1) hc2 hc3 ha0 ha1 hb0 hb1]

private lemma triple_erase_eq {ι : Type*} [DecidableEq ι] {a b c : ι}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Finset ι).erase a = {b, c} ∧
    ({a, b, c} : Finset ι).erase b = {a, c} ∧
    ({a, b, c} : Finset ι).erase c = {a, b} := by
  refine ⟨Finset.erase_insert (by simp [hab, hac]), ?_, ?_⟩
  · rw [Finset.insert_comm a b {c}]; exact Finset.erase_insert (by simp [hab.symm, hbc])
  · rw [Finset.pair_comm b c, Finset.insert_comm a c {b}]
    exact Finset.erase_insert (by simp [hac.symm, hbc.symm])

private lemma expectedGainClosedForm_triple {ι : Type*} [DecidableEq ι] (γ : ι → ℝ)
    {a b c : ι} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    expectedGainClosedForm γ {a, b, c} =
      3 + 2 * (Real.exp (-γ a / 2) * Real.exp (-γ b / 2) +
        Real.exp (-γ a / 2) * Real.exp (-γ c / 2) +
        Real.exp (-γ b / 2) * Real.exp (-γ c / 2)) := by
  have ha_not : a ∉ ({b, c} : Finset ι) := by simp [hab, hac]
  obtain ⟨he_a, he_b, he_c⟩ := triple_erase_eq hab hac hbc
  rw [expectedGainClosedForm_def, Finset.card_insert_of_notMem ha_not, Finset.card_pair hbc,
    Finset.sum_insert ha_not, Finset.sum_pair hbc, he_a, he_b, he_c, Finset.sum_pair hbc,
    Finset.sum_pair hac, Finset.sum_pair hab]
  simp only [sqrt_exp_neg_mul]
  norm_num; ring

private lemma varianceGainClosedForm_triple {ι : Type*} [DecidableEq ι] (γ : ι → ℝ)
    {a b c : ι} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    varianceGainClosedForm γ {a, b, c} =
      var3 (Real.exp (-γ a / 2)) (Real.exp (-γ b / 2)) (Real.exp (-γ c / 2)) := by
  have ha_not : a ∉ ({b, c} : Finset ι) := by simp [hab, hac]
  obtain ⟨he_a, he_b, he_c⟩ := triple_erase_eq hab hac hbc
  obtain ⟨hea_b, hea_c⟩ := pair_erase_eq hbc
  obtain ⟨heb_a, heb_c⟩ := pair_erase_eq hac
  obtain ⟨hec_a, hec_b⟩ := pair_erase_eq hab
  have hexp (z : ι) : Real.exp (-γ z) = Real.exp (-γ z / 2) ^ 2 := by
    rw [sq, ← Real.exp_add]; ring_nf
  rw [varianceGainClosedForm_def, Finset.sum_insert ha_not, Finset.sum_pair hbc,
    Finset.sum_insert ha_not, Finset.sum_pair hbc, he_a, he_b, he_c,
    Finset.sum_pair hbc, Finset.sum_pair hac, Finset.sum_pair hab,
    Finset.sum_pair hbc, Finset.sum_pair hac, Finset.sum_pair hab,
    hea_b, hea_c, heb_a, heb_c, hec_a, hec_b]
  simp only [Finset.sum_singleton, sqrt_exp_neg_mul]
  simp only [hexp a, hexp b, hexp c]
  dsimp [var3]; ring

/-! ### 3. Tie-Breaking Discrepancy and Section V-B Example (`main_results_conf.tex:82-95, 126`) -/

/-- Tie-breaking counterexample refuting the literal Equations (11a)–(11b) cross-reference at
`main_results_conf.tex:126`: for $N = 2$, $\gamma = (0, 1/2)$, and $\Gamma = 1$, both Theorem 1
conditions hold and `dlgSelect` solves Problem 1 (`IsOptimalGainSelection`), yet `dlgSelect`
outputs `{1}` and fails `IsOptimalTotalErrorSelection`. -/
theorem dlgSelect_tie_not_isOptimalTotalErrorSelection :
    let γ : Fin 2 → ℝ := ![0, 1 / 2]
    let Γ : ℝ := 1
    let σ : Fin 2 ≃ Fin 2 := Equiv.refl (Fin 2)
    (∀ i, 0 ≤ γ i ∧ γ i ≤ Real.log (9 / 4)) ∧
    (∀ i, 0 ≤ γ i ∧ γ i ≤ (83 : ℝ) / 100) ∧
    Monotone (γ ∘ σ) ∧
    Γ ≤ expectedGainClosedForm γ ({σ ⟨0, by decide⟩, σ ⟨1, by decide⟩}) ∧
    dlgSelect σ γ Γ = {1} ∧
    IsOptimalGainSelection γ Γ (dlgSelect σ γ Γ) ∧
    ¬ IsOptimalTotalErrorSelection γ Γ (dlgSelect σ γ Γ) := by
  intro γ Γ σ
  have hhalf_le_log : (1 : ℝ) / 2 ≤ Real.log (9 / 4) := by
    have hexp_sq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
      rw [sq, ← Real.exp_add]; ring_nf
    have hexp_lt : Real.exp (1 / 2 : ℝ) < 9 / 4 := by
      have h1 : Real.exp 1 < (9 / 4 : ℝ) ^ 2 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hpos : 0 ≤ Real.exp (1 / 2 : ℝ) := (Real.exp_pos _).le
      nlinarith
    exact (Real.le_log_iff_exp_le (by norm_num)).mpr hexp_lt.le
  have hlog : ∀ i, 0 ≤ γ i ∧ γ i ≤ Real.log (9 / 4) := fun i ↦ by
    fin_cases i
    · exact ⟨le_rfl, Real.log_nonneg (by norm_num)⟩
    · exact ⟨by norm_num [γ], hhalf_le_log⟩
  have h083 : ∀ i, 0 ≤ γ i ∧ γ i ≤ (83 : ℝ) / 100 := fun i ↦ by
    fin_cases i <;> norm_num [γ]
  have hmono : Monotone (γ ∘ σ) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [γ, σ]
  have htwo : Γ ≤ expectedGainClosedForm γ ({σ ⟨0, by decide⟩, σ ⟨1, by decide⟩}) := by
    rw [expectedGainClosedForm_pair γ (by simp [σ])]
    dsimp [Γ]; linarith [Real.exp_pos (-(γ (σ 0) + γ (σ 1)) / 2)]
  have hgreedy : greedySelect σ γ Γ = {0} := by
    have hp1 : chainPrefix σ ⟨1, by decide⟩ = ({0} : Finset (Fin 2)) := by
      ext x; rw [mem_chainPrefix_iff]; fin_cases x <;> decide
    refine greedySelect_eq_chainPrefix_of_minimal σ γ (k₀ := ⟨1, by decide⟩) ?_ ?_ |>.trans hp1
    · rw [hp1, expectedGainClosedForm_singleton]
    · intro j hj
      have hj0 : j = 0 := Fin.ext (by simpa using Nat.lt_one_iff.mp hj)
      rw [hj0, chainPrefix_zero, expectedGainClosedForm_empty]; norm_num [Γ]
  have hrev : reverseGreedySelect σ γ Γ = {1} := by
    rw [reverseGreedySelect_def]
    have hp1 : chainPrefix (Fin.revPerm.trans σ) ⟨1, by decide⟩ = ({1} : Finset (Fin 2)) := by
      ext x; rw [mem_chainPrefix_iff]; fin_cases x <;> decide
    refine greedySelect_eq_chainPrefix_of_minimal (Fin.revPerm.trans σ) γ (k₀ := ⟨1, by decide⟩)
        ?_ ?_ |>.trans hp1
    · rw [hp1, expectedGainClosedForm_singleton]
    · intro j hj
      have hj0 : j = 0 := Fin.ext (by simpa using Nat.lt_one_iff.mp hj)
      rw [hj0, chainPrefix_zero, expectedGainClosedForm_empty]; norm_num [Γ]
  have hdlg : dlgSelect σ γ Γ = {1} := by
    rw [dlgSelect_apply, hgreedy, ← reverseGreedySelect_def, hrev,
      varianceGainClosedForm_singleton, varianceGainClosedForm_singleton, ite_eq_right_iff]
    exact fun h ↦ absurd h (lt_irrefl _)
  have hopt_gain : IsOptimalGainSelection γ Γ (dlgSelect σ γ Γ) :=
    dlgSelect_isOptimalGainSelection_of_two_feasible (by decide) σ (fun i ↦ (hlog i).1) hmono htwo
  have hnot_tot : ¬ IsOptimalTotalErrorSelection γ Γ (dlgSelect σ γ Γ) := by
    rw [hdlg, isOptimalTotalErrorSelection_iff]
    rintro ⟨_, hmin⟩
    have h0 := hmin {0} (by rw [expectedGainClosedForm_singleton])
    rw [totalEffectiveError_singleton, totalEffectiveError_singleton] at h0
    dsimp [γ] at h0; norm_num at h0
  exact ⟨hlog, h083, hmono, htwo, hdlg, hopt_gain, hnot_tot⟩

/-- **Section V-B Numerical Example (`main_results_conf.tex:86-93`) — Pair expected gain bounds**:
for $\gamma = (0.4, 0.6, 3, 5)$ and $\Gamma = 3.3$, the two smallest-error agents satisfy
$3.213 < \mathbb{E}[\overline{G}(\{0, 1\})] < 3.3$, and every subset of size at most $2$ falls
strictly below $\Gamma$. -/
theorem exampleOne_expectedGain_pair_bounds :
    let γ : Fin 4 → ℝ := ![2 / 5, 3 / 5, 3, 5]
    3213 / 1000 < expectedGainClosedForm γ {0, 1} ∧
    expectedGainClosedForm γ {0, 1} < 33 / 10 ∧
    ∀ S : Finset (Fin 4), S.card ≤ 2 → expectedGainClosedForm γ S < 33 / 10 := by
  intro γ
  have hpair : expectedGainClosedForm γ {0, 1} = 2 + 2 * Real.exp (-1 / 2) := by
    rw [expectedGainClosedForm_pair γ (by decide)]
    have hsum : -(γ 0 + γ 1) / 2 = -1 / 2 := by dsimp [γ]; norm_num
    rw [hsum]
  rcases exp_neg_half_tight_bounds with ⟨hlo, hhi⟩
  have hgt : 3213 / 1000 < expectedGainClosedForm γ {0, 1} := by rw [hpair]; linarith
  have hlt : expectedGainClosedForm γ {0, 1} < 33 / 10 := by rw [hpair]; linarith
  have hmono : Monotone (γ ∘ Equiv.refl (Fin 4)) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> (first | exact absurd hij (by decide) | norm_num [γ])
  refine ⟨hgt, hlt, fun S hScard ↦ ?_⟩
  rcases Nat.lt_or_eq_of_le hScard with hlt2 | heq2
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hlt2) with h0 | h1
    · rw [Finset.card_eq_zero.mp h0, expectedGainClosedForm_empty]; norm_num
    · rcases Finset.card_eq_one.mp h1 with ⟨a, rfl⟩
      rw [expectedGainClosedForm_singleton]; norm_num
  · rcases expectedGainClosedForm_le_chainPrefix (Equiv.refl (Fin 4)) hmono S with ⟨hk, hgain⟩
    have hpref2 : chainPrefix (Equiv.refl (Fin 4)) ⟨S.card, hk⟩ = {0, 1} := by
      ext x; rw [mem_chainPrefix_iff]
      simp only [Equiv.refl_symm, Equiv.refl_apply, heq2]; fin_cases x <;> decide
    rw [hpref2] at hgain; exact hgain.trans_lt hlt

/-- **Section V-B Numerical Example and Figure 2 (`main_results_conf.tex:86-93`) — Three-agent
subset comparisons**: for $\gamma = (0.4, 0.6, 3, 5)$ and $\Gamma = 3.3$, all four $3$-agent
subsets are feasible with exact total effective errors $4, 6, 8.4, 8.6$, and
$\mathcal{S}_4 = \{1, 2, 3\}$ strictly minimizes the gain variance among them. -/
theorem exampleOne_threeSubsets_props :
    let γ : Fin 4 → ℝ := ![2 / 5, 3 / 5, 3, 5]
    let S₁ : Finset (Fin 4) := {0, 1, 2}
    let S₂ : Finset (Fin 4) := {0, 1, 3}
    let S₃ : Finset (Fin 4) := {0, 2, 3}
    let S₄ : Finset (Fin 4) := {1, 2, 3}
    (33 / 10 ≤ expectedGainClosedForm γ S₁ ∧
      33 / 10 ≤ expectedGainClosedForm γ S₂ ∧
      33 / 10 ≤ expectedGainClosedForm γ S₃ ∧
      33 / 10 ≤ expectedGainClosedForm γ S₄) ∧
    (totalEffectiveError γ S₁ = 4 ∧
      totalEffectiveError γ S₂ = 6 ∧
      totalEffectiveError γ S₃ = 42 / 5 ∧
      totalEffectiveError γ S₄ = 43 / 5) ∧
    (varianceGainClosedForm γ S₄ < varianceGainClosedForm γ S₁ ∧
      varianceGainClosedForm γ S₄ < varianceGainClosedForm γ S₂ ∧
      varianceGainClosedForm γ S₄ < varianceGainClosedForm γ S₃) := by
  intro γ S₁ S₂ S₃ S₄
  rcases exp_neg_one_fifth_bounds with ⟨ha_lo, ha_hi⟩
  rcases exp_neg_three_tenths_bounds with ⟨hb_lo, hb_hi⟩
  rcases exp_neg_three_halves_bounds with ⟨hc_lo, hc_hi⟩
  rcases exp_neg_five_halves_bounds with ⟨hd_lo, hd_hi⟩
  have hγ0 : -γ 0 / 2 = -1 / 5 := by dsimp [γ]; norm_num
  have hγ1 : -γ 1 / 2 = -3 / 10 := by dsimp [γ]; norm_num
  have hγ2 : -γ 2 / 2 = -3 / 2 := by dsimp [γ]
  have hγ3 : -γ 3 / 2 = -5 / 2 := by dsimp [γ]
  have hfeas4 : 33 / 10 ≤ expectedGainClosedForm γ S₄ := by
    rw [show S₄ = {1, 2, 3} from rfl, expectedGainClosedForm_triple γ (by decide) (by decide)
      (by decide), hγ1, hγ2, hγ3]
    nlinarith [Real.exp_pos (-3 / 10), Real.exp_pos (-3 / 2), Real.exp_pos (-5 / 2)]
  have hfeas3 : 33 / 10 ≤ expectedGainClosedForm γ S₃ := by
    rw [show S₃ = {0, 2, 3} from rfl, expectedGainClosedForm_triple γ (by decide) (by decide)
      (by decide), hγ0, hγ2, hγ3]
    nlinarith [Real.exp_pos (-1 / 5), Real.exp_pos (-3 / 2), Real.exp_pos (-5 / 2)]
  have hfeas2 : 33 / 10 ≤ expectedGainClosedForm γ S₂ := by
    rw [show S₂ = {0, 1, 3} from rfl, expectedGainClosedForm_triple γ (by decide) (by decide)
      (by decide), hγ0, hγ1, hγ3]
    nlinarith [Real.exp_pos (-1 / 5), Real.exp_pos (-3 / 10), Real.exp_pos (-5 / 2)]
  have hfeas1 : 33 / 10 ≤ expectedGainClosedForm γ S₁ := by
    rw [show S₁ = {0, 1, 2} from rfl, expectedGainClosedForm_triple γ (by decide) (by decide)
      (by decide), hγ0, hγ1, hγ2]
    nlinarith [Real.exp_pos (-1 / 5), Real.exp_pos (-3 / 10), Real.exp_pos (-3 / 2)]
  have htot1 : totalEffectiveError γ S₁ = 4 := by simp [S₁, γ]; norm_num
  have htot2 : totalEffectiveError γ S₂ = 6 := by simp [S₂, γ]; norm_num
  have htot3 : totalEffectiveError γ S₃ = 42 / 5 := by simp [S₃, γ]; norm_num
  have htot4 : totalEffectiveError γ S₄ = 43 / 5 := by simp [S₄, γ]; norm_num
  have hvar4 : varianceGainClosedForm γ S₄ < 679 / 100 := by
    rw [show S₄ = {1, 2, 3} from rfl,
      varianceGainClosedForm_triple γ (by decide) (by decide) (by decide), hγ1, hγ2, hγ3]
    exact (var3_le_var3Bound (by norm_num) hb_lo.le hb_hi.le (by norm_num) (by norm_num) hc_lo.le
      hc_hi.le (by norm_num) (by norm_num) hd_lo.le hd_hi.le (by norm_num)).trans_lt
      (by dsimp [var3Bound]; norm_num)
  have hvar1 : 679 / 100 < varianceGainClosedForm γ S₁ := by
    rw [show S₁ = {0, 1, 2} from rfl,
      varianceGainClosedForm_triple γ (by decide) (by decide) (by decide), hγ0, hγ1, hγ2]
    exact lt_of_lt_of_le (by dsimp [var3Bound]; norm_num)
      (var3Bound_le_var3 (by norm_num) ha_lo.le ha_hi.le (by norm_num) (by norm_num) hb_lo.le
        hb_hi.le (by norm_num) (by norm_num) hc_lo.le hc_hi.le (by norm_num))
  have hvar2 : 679 / 100 < varianceGainClosedForm γ S₂ := by
    rw [show S₂ = {0, 1, 3} from rfl,
      varianceGainClosedForm_triple γ (by decide) (by decide) (by decide), hγ0, hγ1, hγ3]
    exact lt_of_lt_of_le (by dsimp [var3Bound]; norm_num)
      (var3Bound_le_var3 (by norm_num) ha_lo.le ha_hi.le (by norm_num) (by norm_num) hb_lo.le
        hb_hi.le (by norm_num) (by norm_num) hd_lo.le hd_hi.le (by norm_num))
  have hvar3 : 679 / 100 < varianceGainClosedForm γ S₃ := by
    rw [show S₃ = {0, 2, 3} from rfl,
      varianceGainClosedForm_triple γ (by decide) (by decide) (by decide), hγ0, hγ2, hγ3]
    exact lt_of_lt_of_le (by dsimp [var3Bound]; norm_num)
      (var3Bound_le_var3 (by norm_num) ha_lo.le ha_hi.le (by norm_num) (by norm_num) hc_lo.le
        hc_hi.le (by norm_num) (by norm_num) hd_lo.le hd_hi.le (by norm_num))
  exact ⟨⟨hfeas1, hfeas2, hfeas3, hfeas4⟩, ⟨htot1, htot2, htot3, htot4⟩,
    ⟨hvar4.trans hvar1, hvar4.trans hvar2, hvar4.trans hvar3⟩⟩

/-- **Section V-B Numerical Example (`main_results_conf.tex:86-93`) — Greedy suboptimality and DLG
optimality**: for $\gamma = (0.4, 0.6, 3, 5)$ and $\Gamma = 3.3$, `greedySelect` outputs
$\{0, 1, 2\}$ which fails Problem 1, whereas `reverseGreedySelect` and `dlgSelect` output
$\{1, 2, 3\}$, the unique global optimum of Problem 1. -/
theorem exampleOne_greedy_suboptimal_and_dlg_optimal :
    let γ : Fin 4 → ℝ := ![2 / 5, 3 / 5, 3, 5]
    let Γ : ℝ := 33 / 10
    let σ : Fin 4 ≃ Fin 4 := Equiv.refl (Fin 4)
    greedySelect σ γ Γ = {0, 1, 2} ∧
    reverseGreedySelect σ γ Γ = {1, 2, 3} ∧
    dlgSelect σ γ Γ = {1, 2, 3} ∧
    IsOptimalGainSelection γ Γ {1, 2, 3} ∧
    (∀ S : Finset (Fin 4), Γ ≤ expectedGainClosedForm γ S → S ≠ {1, 2, 3} →
      varianceGainClosedForm γ {1, 2, 3} < varianceGainClosedForm γ S) ∧
    ¬ IsOptimalGainSelection γ Γ (greedySelect σ γ Γ) := by
  intro γ Γ σ
  rcases exampleOne_expectedGain_pair_bounds with ⟨_, _, hle2⟩
  rcases exampleOne_threeSubsets_props with ⟨⟨hfeas1, _, _, hfeas4⟩, _, ⟨hlt1, hlt2, hlt3⟩⟩
  have hgreedy : greedySelect σ γ Γ = {0, 1, 2} := by
    have hp3 : chainPrefix σ ⟨3, by decide⟩ = ({0, 1, 2} : Finset (Fin 4)) := by
      ext x; rw [mem_chainPrefix_iff]; fin_cases x <;> decide
    refine greedySelect_eq_chainPrefix_of_minimal σ γ (k₀ := ⟨3, by decide⟩) ?_ ?_ |>.trans hp3
    · rw [hp3]; exact hfeas1
    · intro j hj; refine hle2 _ ?_; rw [card_chainPrefix]; dsimp at hj; omega
  have hrev : reverseGreedySelect σ γ Γ = {1, 2, 3} := by
    rw [reverseGreedySelect_def]
    have hp3 :
        chainPrefix (Fin.revPerm.trans σ) ⟨3, by decide⟩ = ({1, 2, 3} : Finset (Fin 4)) := by
      ext x; rw [mem_chainPrefix_iff]; fin_cases x <;> decide
    refine greedySelect_eq_chainPrefix_of_minimal (Fin.revPerm.trans σ) γ (k₀ := ⟨3, by decide⟩)
        ?_ ?_ |>.trans hp3
    · rw [hp3]; exact hfeas4
    · intro j hj; refine hle2 _ ?_; rw [card_chainPrefix]; dsimp at hj; omega
  have hdlg : dlgSelect σ γ Γ = {1, 2, 3} := by
    rw [dlgSelect_def, hgreedy, hrev]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hlt1.not_gt
  have huniq :
      ∀ S : Finset (Fin 4), Γ ≤ expectedGainClosedForm γ S → S ≠ {1, 2, 3} →
        varianceGainClosedForm γ {1, 2, 3} < varianceGainClosedForm γ S := by
    intro S hS hne
    have hcard_ge : 3 ≤ S.card := by by_contra hlt; exact (hle2 S (by omega)).not_ge hS
    have hcard_le : S.card ≤ 4 := by simpa using Finset.card_le_univ S
    rcases Nat.lt_or_eq_of_le hcard_ge with h4 | h3
    · have huniv : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using by omega)
      exact hlt1.trans_le
        (varianceGainClosedForm_mono γ (by rw [huniv]; exact Finset.subset_univ _))
    · have hcompl_card : Sᶜ.card = 1 := by rw [Finset.card_compl, Fintype.card_fin, ← h3]
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcompl_card
      have hS_erase : S = Finset.univ.erase x := by
        ext y; simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        have := Finset.mem_compl (s := S) (a := y); rw [hx, Finset.mem_singleton] at this; tauto
      fin_cases x
      · exact absurd (by rw [hS_erase]; decide : S = {1, 2, 3}) hne
      · rw [show S = {0, 2, 3} by rw [hS_erase]; decide]; exact hlt3
      · rw [show S = {0, 1, 3} by rw [hS_erase]; decide]; exact hlt2
      · rw [show S = {0, 1, 2} by rw [hS_erase]; decide]; exact hlt1
  have hopt : IsOptimalGainSelection γ Γ {1, 2, 3} :=
    isOptimalGainSelection_iff.mpr ⟨hfeas4, fun S hS ↦ by
      by_cases hEq : S = {1, 2, 3}; · rw [hEq]
      · exact (huniq S hS hEq).le⟩
  have hnot_greedy : ¬ IsOptimalGainSelection γ Γ (greedySelect σ γ Γ) := by
    rw [hgreedy, isOptimalGainSelection_iff]
    rintro ⟨_, hmin⟩
    exact hlt1.not_ge (hmin {1, 2, 3} hfeas4)
  exact ⟨hgreedy, hrev, hdlg, hopt, huniq, hnot_greedy⟩

/-! ### 4. Supplemental Five-Agent Threshold-Shift Numerical Example -/

private noncomputable def simGamma : Fin 5 → ℝ := ![1, 2, 11, 12, 13]

private lemma sim_gamma_pair_ge_three {x y : Fin 5} (hxy : x ≠ y) :
    (3 : ℝ) ≤ simGamma x + simGamma y := by
  fin_cases x <;> fin_cases y <;> first | exact absurd rfl hxy | norm_num [simGamma]

private lemma sim_pair_sum_ge_twelve {a b : Fin 5} (hab : a ≠ b)
    (hne : ({a, b} : Finset (Fin 5)) ≠ {0, 1}) :
    (12 : ℝ) ≤ simGamma a + simGamma b := by
  fin_cases a <;> fin_cases b <;>
    first | exact absurd rfl hab | exact absurd (by decide) hne | norm_num [simGamma]

private lemma exp_neg_eleven_half_lt : Real.exp (-11 / 2 : ℝ) < 1 / 100 := by
  have hsq : Real.exp (-11 / 2 : ℝ) ^ 2 = Real.exp (-11 : ℝ) := by
    rw [sq, ← Real.exp_add]; ring_nf
  have he11_pow : Real.exp (-11 : ℝ) < (2 / 5 : ℝ) ^ 11 := by
    simpa using exp_neg_nat_lt_pow (by decide : (11 : ℕ) ≠ 0)
  exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) (hsq.symm ▸ he11_pow.trans (by norm_num))

private lemma sim_gain_lt_of_card_le_two_ne {S : Finset (Fin 5)} (hcard : S.card ≤ 2)
    (hne : S ≠ {0, 1}) :
    expectedGainClosedForm simGamma S < 24 / 10 := by
  rcases Nat.lt_or_eq_of_le hcard with hlt2 | h2
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hlt2) with h0 | h1
    · rw [Finset.card_eq_zero.mp h0, expectedGainClosedForm_empty]; norm_num
    · rcases Finset.card_eq_one.mp h1 with ⟨a, rfl⟩
      rw [expectedGainClosedForm_singleton]; norm_num
  · rcases Finset.card_eq_two.mp h2 with ⟨a, b, hab, rfl⟩
    have hsum_ge : 12 ≤ simGamma a + simGamma b := sim_pair_sum_ge_twelve hab hne
    rw [expectedGainClosedForm_pair simGamma hab]
    have hexp_le : Real.exp (-(simGamma a + simGamma b) / 2) ≤ Real.exp (-6) :=
      Real.exp_le_exp.mpr (by linarith)
    have hexp6 : Real.exp (-6 : ℝ) < (2 / 5 : ℝ) ^ 6 := by
      simpa using exp_neg_nat_lt_pow (by decide : (6 : ℕ) ≠ 0)
    linarith

private lemma sim_subset_var_ge {S : Finset (Fin 5)} {k : ℕ} (hk : k = 3 ∨ k = 4)
    (hSk : k ≤ S.card) :
    (k : ℝ) * ((k : ℝ) - 1) * (117 / 125 : ℝ) ^ 2 ≤ varianceGainClosedForm simGamma S := by
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hSk
  have hT_var : (k : ℝ) * ((k : ℝ) - 1) * (117 / 125 : ℝ) ^ 2 ≤
      varianceGainClosedForm simGamma T := by
    rw [varianceGainClosedForm_def]
    have htriple_nn : 0 ≤ 2 * ∑ i ∈ T, ∑ j ∈ T.erase i, ∑ l ∈ (T.erase i).erase j,
        (1 - Real.exp (-simGamma i)) ^ 2 * √(Real.exp (-simGamma j) * Real.exp (-simGamma l)) :=
      mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))
    have he3 : Real.exp (-3 : ℝ) < 8 / 125 := by
      simpa using (exp_neg_nat_lt_pow (by decide : (3 : ℕ) ≠ 0)).trans_eq (by norm_num)
    have hterm : ∀ x ∈ T, ∀ y ∈ T.erase x,
        (117 / 125 : ℝ) ^ 2 ≤ (1 - Real.exp (-simGamma x) * Real.exp (-simGamma y)) ^ 2 := by
      intro x _ y hy
      have hsum3 := sim_gamma_pair_ge_three (Finset.ne_of_mem_erase hy).symm
      have hexp_le : Real.exp (-simGamma x) * Real.exp (-simGamma y) ≤ Real.exp (-3) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
      have hpos : 0 ≤ Real.exp (-simGamma x) * Real.exp (-simGamma y) := by positivity
      nlinarith
    have h1 : (∑ i ∈ T, ∑ _j ∈ T.erase i, (117 / 125 : ℝ) ^ 2) ≤
        ∑ i ∈ T, ∑ j ∈ T.erase i, (1 - Real.exp (-simGamma i) * Real.exp (-simGamma j)) ^ 2 :=
      Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ hterm i hi j hj
    have hconst : (∑ i ∈ T, ∑ _j ∈ T.erase i, (117 / 125 : ℝ) ^ 2) =
        (k : ℝ) * ((k : ℝ) - 1) * (117 / 125 : ℝ) ^ 2 := by
      have hinner (i : Fin 5) (hi : i ∈ T) :
          (∑ _j ∈ T.erase i, (117 / 125 : ℝ) ^ 2) = ((k : ℝ) - 1) * (117 / 125 : ℝ) ^ 2 := by
        rw [Finset.sum_const, Finset.card_erase_of_mem hi, hTcard, nsmul_eq_mul,
          Nat.cast_sub (by omega), Nat.cast_one]
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, hTcard, nsmul_eq_mul]; ring
    linarith
  exact hT_var.trans (varianceGainClosedForm_mono _ hTS)

private lemma sim_exp_half_le {i : Fin 5} (hi : 11 ≤ simGamma i) :
    Real.exp (-simGamma i / 2) ≤ 1 / 100 :=
  (Real.exp_le_exp.mpr (by linarith)).trans exp_neg_eleven_half_lt.le

private lemma sim_var234_lt :
    varianceGainClosedForm simGamma {2, 3, 4} < 60013 / 10000 := by
  rw [varianceGainClosedForm_triple _ (by decide) (by decide) (by decide)]
  have hle := var3_le_var3Bound le_rfl (Real.exp_pos _).le (sim_exp_half_le (i := 2)
    (by norm_num [simGamma])) (by norm_num) le_rfl (Real.exp_pos _).le
    (sim_exp_half_le (i := 3) (by norm_num [simGamma])) (by norm_num) le_rfl (Real.exp_pos _).le
    (sim_exp_half_le (i := 4) (by norm_num [simGamma])) (by norm_num)
  exact hle.trans_lt (by dsimp [var3Bound]; norm_num)

private lemma sim_var01z_gt {z : Fin 5} (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    (60013 : ℝ) / 10000 < varianceGainClosedForm simGamma {0, 1, z} := by
  rw [varianceGainClosedForm_triple _ (by decide) hz0.symm hz1.symm]
  have h0 : -simGamma 0 / 2 = -1 / 2 := by norm_num [simGamma]
  have h1 : -simGamma 1 / 2 = -1 := by norm_num [simGamma]
  have hgz : (11 : ℝ) ≤ simGamma z := by
    fin_cases z <;> first | exact absurd rfl hz0 | exact absurd rfl hz1 | norm_num [simGamma]
  have ha_lo : (606 : ℝ) / 1000 ≤ Real.exp (-simGamma 0 / 2) := by
    rw [h0]; linarith [exp_neg_half_tight_bounds.1]
  have ha_hi : Real.exp (-simGamma 0 / 2) ≤ 607 / 1000 := by
    rw [h0]; linarith [exp_neg_half_tight_bounds.2]
  have hb_lo : (1 : ℝ) / 3 ≤ Real.exp (-simGamma 1 / 2) := by
    rw [h1]; exact exp_neg_one_bounds.1.le
  have hb_hi : Real.exp (-simGamma 1 / 2) ≤ 2 / 5 := by
    rw [h1]; exact exp_neg_one_bounds.2.le
  have hge := var3Bound_le_var3 (by norm_num) ha_lo ha_hi (by norm_num)
    (by norm_num) hb_lo hb_hi (by norm_num) le_rfl (Real.exp_pos _).le (sim_exp_half_le hgz)
    (by norm_num)
  exact lt_of_lt_of_le (by dsimp [var3Bound]; norm_num) hge

private lemma sim_var_single_small_gt {a b c : Fin 5} (ha : a = 0 ∨ a = 1)
    (hb0 : b ≠ 0) (hb1 : b ≠ 1) (hc0 : c ≠ 0) (hc1 : c ≠ 1) (hbc : b ≠ c) :
    (60013 : ℝ) / 10000 < varianceGainClosedForm simGamma {a, b, c} := by
  wlog hle_bc : simGamma b ≤ simGamma c generalizing b c
  · rw [Finset.pair_comm b c]
    exact this hc0 hc1 hb0 hb1 hbc.symm (le_of_not_ge hle_bc)
  have hab : a ≠ b := by rcases ha with rfl | rfl <;> [exact hb0.symm; exact hb1.symm]
  have hac : a ≠ c := by rcases ha with rfl | rfl <;> [exact hc0.symm; exact hc1.symm]
  rw [varianceGainClosedForm_triple _ hab hac hbc]
  have ha_bnd : 1 ≤ simGamma a ∧ simGamma a ≤ 2 := by
    rcases ha with rfl | rfl <;> norm_num [simGamma]
  have hb_bnd : 11 ≤ simGamma b ∧ simGamma b ≤ 12 := by
    fin_cases b <;> fin_cases c <;>
      first
        | exact absurd rfl hb0 | exact absurd rfl hb1
        | exact absurd rfl hc0 | exact absurd rfl hc1 | exact absurd rfl hbc
        | (norm_num [simGamma] at hle_bc; done)
        | norm_num [simGamma]
  have hc_bnd : 11 ≤ simGamma c := by
    fin_cases c <;> first | exact absurd rfl hc0 | exact absurd rfl hc1 | norm_num [simGamma]
  have ha_lo : (1 : ℝ) / 3 ≤ Real.exp (-simGamma a / 2) :=
    exp_neg_one_bounds.1.le.trans (Real.exp_le_exp.mpr (by linarith))
  have ha_hi : Real.exp (-simGamma a / 2) ≤ 61 / 100 :=
    (Real.exp_le_exp.mpr (show -simGamma a / 2 ≤ -1 / 2 by linarith)).trans
      (by linarith [exp_neg_half_tight_bounds.2])
  have hb_lo : (1 / 3 : ℝ) ^ 6 ≤ Real.exp (-simGamma b / 2) := by
    have hpow : (1 / 3 : ℝ) ^ 6 ≤ Real.exp (-6 : ℝ) := by
      rw [show (-6 : ℝ) = ((6 : ℕ) : ℝ) * (-1) by norm_num, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) exp_neg_one_bounds.1.le 6
    exact hpow.trans (Real.exp_le_exp.mpr (by linarith))
  have hge := var3Bound_le_var3 (by norm_num) ha_lo ha_hi (by norm_num) (by norm_num) hb_lo
    (sim_exp_half_le hb_bnd.1) (by norm_num) le_rfl (Real.exp_pos _).le (sim_exp_half_le hc_bnd)
    (by norm_num)
  exact lt_of_lt_of_le (by dsimp [var3Bound]; norm_num) hge

/-- **Supplemental five-agent threshold example — Low threshold $\Gamma = 2.4$**: for
$\gamma = (1, 2, 11, 12, 13)$ and $\Gamma = 2.4$, $\{0, 1\}$ is feasible and is the unique global
Problem 1 optimum. -/
theorem simExample_optimal_low_threshold :
    let γ : Fin 5 → ℝ := ![1, 2, 11, 12, 13]
    let Γ : ℝ := 24 / 10
    IsOptimalGainSelection γ Γ {0, 1} ∧
      ∀ S : Finset (Fin 5), Γ ≤ expectedGainClosedForm γ S → S ≠ {0, 1} →
        varianceGainClosedForm γ {0, 1} < varianceGainClosedForm γ S := by
  intro γ Γ
  have hγ : γ = simGamma := rfl
  rw [hγ]
  rcases exp_neg_three_halves_bounds with ⟨he32_lo, _⟩
  have hfeas01 : Γ ≤ expectedGainClosedForm simGamma {0, 1} := by
    rw [expectedGainClosedForm_pair simGamma (by decide),
      show -(simGamma 0 + simGamma 1) / 2 = -3 / 2 by norm_num [simGamma]]
    dsimp [Γ]; linarith
  have hvar01 : varianceGainClosedForm simGamma {0, 1} < 2 := by
    rw [varianceGainClosedForm_pair simGamma (by decide),
      show -(simGamma 0 + simGamma 1) = -3 by norm_num [simGamma]]
    have hpos := Real.exp_pos (-3 : ℝ)
    have hlt1 : Real.exp (-3 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    nlinarith
  have huniq : ∀ S : Finset (Fin 5), Γ ≤ expectedGainClosedForm simGamma S → S ≠ {0, 1} →
      varianceGainClosedForm simGamma {0, 1} < varianceGainClosedForm simGamma S := by
    intro S hS hne
    have hcard3 : 3 ≤ S.card := by
      by_contra hlt
      exact (sim_gain_lt_of_card_le_two_ne (by omega) hne).not_ge (by dsimp [Γ] at hS; exact hS)
    have h2lt : (2 : ℝ) < (3 : ℕ) * ((3 : ℕ) - 1) * (117 / 125 : ℝ) ^ 2 := by norm_num
    linarith [sim_subset_var_ge (Or.inl rfl) hcard3]
  refine ⟨isOptimalGainSelection_iff.mpr ⟨hfeas01, fun S hS ↦ ?_⟩, huniq⟩
  by_cases hEq : S = {0, 1}
  · rw [hEq]
  · exact (huniq S hS hEq).le

/-- **Supplemental five-agent threshold example — High threshold $\Gamma = 2.5$**: for
$\gamma = (1, 2, 11, 12, 13)$ and $\Gamma = 2.5$, $\{0, 1\}$ becomes infeasible, and $\{2, 3, 4\}$
is feasible and is the unique global Problem 1 optimum. -/
theorem simExample_optimal_high_threshold :
    let γ : Fin 5 → ℝ := ![1, 2, 11, 12, 13]
    let Γ : ℝ := 25 / 10
    expectedGainClosedForm γ {0, 1} < Γ ∧
    IsOptimalGainSelection γ Γ {2, 3, 4} ∧
    ∀ S : Finset (Fin 5), Γ ≤ expectedGainClosedForm γ S → S ≠ {2, 3, 4} →
      varianceGainClosedForm γ {2, 3, 4} < varianceGainClosedForm γ S := by
  intro γ Γ
  have hγ : γ = simGamma := rfl
  rw [hγ]
  rcases exp_neg_three_halves_bounds with ⟨_, he32_hi⟩
  have hinfeas01 : expectedGainClosedForm simGamma {0, 1} < Γ := by
    rw [expectedGainClosedForm_pair simGamma (by decide),
      show -(simGamma 0 + simGamma 1) / 2 = -3 / 2 by norm_num [simGamma]]
    dsimp [Γ]; linarith
  have hfeas234 : Γ ≤ expectedGainClosedForm simGamma {2, 3, 4} := by
    rw [expectedGainClosedForm_def, show ({2, 3, 4} : Finset (Fin 5)).card = 3 by decide]
    have hnn : 0 ≤ ∑ i ∈ ({2, 3, 4} : Finset (Fin 5)),
        ∑ j ∈ ({2, 3, 4} : Finset (Fin 5)).erase i,
          √(Real.exp (-simGamma i) * Real.exp (-simGamma j)) :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _
    dsimp [Γ]; linarith
  have huniq : ∀ S : Finset (Fin 5), Γ ≤ expectedGainClosedForm simGamma S → S ≠ {2, 3, 4} →
      varianceGainClosedForm simGamma {2, 3, 4} < varianceGainClosedForm simGamma S := by
    intro S hS hne
    have hcard3 : 3 ≤ S.card := by
      by_contra hlt
      by_cases h01 : S = {0, 1}
      · rw [h01] at hS; exact hinfeas01.not_ge hS
      · have h24 := sim_gain_lt_of_card_le_two_ne (by omega) h01; dsimp [Γ] at hS; linarith
    rcases Nat.lt_or_eq_of_le hcard3 with h4 | h3
    · have hgap : (60013 : ℝ) / 10000 < (4 : ℕ) * ((4 : ℕ) - 1) * (117 / 125 : ℝ) ^ 2 := by
        norm_num
      exact sim_var234_lt.trans (hgap.trans_le (sim_subset_var_ge (Or.inr rfl) h4))
    · have h01_mem : (0 : Fin 5) ∈ S ∨ (1 : Fin 5) ∈ S := by
        by_contra hnone; push Not at hnone
        have hsub : S ⊆ ({2, 3, 4} : Finset (Fin 5)) := fun x hx ↦ by
          fin_cases x <;> first | exact absurd hx hnone.1 | exact absurd hx hnone.2 | decide
        exact hne (Finset.eq_of_subset_of_card_le hsub (by rw [← h3]; decide))
      have hbound : (60013 : ℝ) / 10000 < varianceGainClosedForm simGamma S := by
        by_cases hboth : (0 : Fin 5) ∈ S ∧ (1 : Fin 5) ∈ S
        · have h1_er : (1 : Fin 5) ∈ S.erase 0 := Finset.mem_erase.mpr ⟨by decide, hboth.2⟩
          obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp
            (by rw [Finset.card_erase_of_mem h1_er, Finset.card_erase_of_mem hboth.1, ← h3])
          have hz_er : z ∈ (S.erase 0).erase 1 := hz_eq ▸ Finset.mem_singleton_self z
          rw [show S = {0, 1, z} by
            rw [← Finset.insert_erase hboth.1, ← Finset.insert_erase h1_er, hz_eq]]
          exact sim_var01z_gt (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hz_er))
            (Finset.ne_of_mem_erase hz_er)
        · obtain ⟨a, haS, ha01, h0er, h1er⟩ : ∃ a : Fin 5,
              a ∈ S ∧ (a = 0 ∨ a = 1) ∧ (0 : Fin 5) ∉ S.erase a ∧ (1 : Fin 5) ∉ S.erase a := by
            rcases h01_mem with h0 | h1
            · exact ⟨0, h0, Or.inl rfl, Finset.notMem_erase 0 S,
                fun h ↦ hboth ⟨h0, Finset.mem_of_mem_erase h⟩⟩
            · exact ⟨1, h1, Or.inr rfl, fun h ↦ hboth ⟨Finset.mem_of_mem_erase h, h1⟩,
                Finset.notMem_erase 1 S⟩
          obtain ⟨b, c, hbc, hbc_eq⟩ :=
            Finset.card_eq_two.mp (by rw [Finset.card_erase_of_mem haS, ← h3])
          have hb_er : b ∈ S.erase a := hbc_eq ▸ Finset.mem_insert_self b {c}
          have hc_er : c ∈ S.erase a :=
            hbc_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self c)
          rw [show S = {a, b, c} by rw [← Finset.insert_erase haS, hbc_eq]]
          exact sim_var_single_small_gt ha01 (fun h ↦ h0er (h ▸ hb_er))
            (fun h ↦ h1er (h ▸ hb_er)) (fun h ↦ h0er (h ▸ hc_er)) (fun h ↦ h1er (h ▸ hc_er)) hbc
      exact sim_var234_lt.trans hbound
  refine ⟨hinfeas01, isOptimalGainSelection_iff.mpr ⟨hfeas234, fun S hS ↦ ?_⟩, huniq⟩
  by_cases hEq : S = {2, 3, 4}
  · rw [hEq]
  · exact (huniq S hS hEq).le

end Papers.arxiv_2003_12637
