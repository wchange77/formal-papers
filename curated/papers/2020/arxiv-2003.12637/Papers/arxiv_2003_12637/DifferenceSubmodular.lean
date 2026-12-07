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

public import PaperLib.Optimization.Combinatorial.Greedy
public import PaperLib.Optimization.Combinatorial.SubmodularSupermodular
public import PaperLib.Optimization.Combinatorial.PseudoBoolean.Submodular
public import Papers.arxiv_2003_12637.Defs
public import Papers.arxiv_2003_12637.GainMoments

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Supermodularity, Submodular-Supermodular Procedure, and Difference-of-Submodular Algorithm

This module formalizes Definition 1 (submodularity/supermodularity), Theorem 2 (supermodularity
of expected gain and gain variance), Definition 2 and the Narasimhan–Bilmes (2005)
Submodular-Supermodular Procedure (SSP), and Algorithm 3 (Difference-of-Submodular, DoS) with
finite termination, regularized local optimality, and suboptimality ratio guarantees from
`arXiv:2003.12637v2` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2003_12637.isSubmodular_iff_insert_sub`,
  `Papers.arxiv_2003_12637.isSupermodular_iff_marginalReturn_monotone`,
  `Papers.arxiv_2003_12637.isSupermodular_iff_insert_sub`,
  `Papers.arxiv_2003_12637.isSupermodular_iff_submodular_neg`: marginal-difference
  characterizations of submodularity and supermodularity on finite subsets (Definition 1).
- `Papers.arxiv_2003_12637.marginalReturn_expectedGainClosedForm`,
  `Papers.arxiv_2003_12637.marginalReturn_varianceGainClosedForm`,
  `Papers.arxiv_2003_12637.isSupermodular_expectedGainClosedForm`,
  `Papers.arxiv_2003_12637.isSupermodular_varianceGainClosedForm`,
  `Papers.arxiv_2003_12637.isSupermodular_integral_nominalBeamformingGain`,
  `Papers.arxiv_2003_12637.isSupermodular_variance_nominalBeamformingGain`:
  exact marginal-return identities and supermodularity of $\mathbb{E}[\overline{G}(S)]$ and
  $\mathrm{Var}(\overline{G}(S))$ (Theorem 2, closed-form and 3D Gaussian localization model).
- `Papers.arxiv_2003_12637.ConvergesToLocalMin`, `Papers.arxiv_2003_12637.sspPerm`,
  `Papers.arxiv_2003_12637.sspModularApprox`, `Papers.arxiv_2003_12637.sspModularApprox_le`,
  `Papers.arxiv_2003_12637.sspModularApprox_eq`,
  `Papers.arxiv_2003_12637.sspModularApprox_ge_sdiff`,
  `Papers.arxiv_2003_12637.IsSSPLocalMin`, `Papers.arxiv_2003_12637.sspStep`,
  `Papers.arxiv_2003_12637.sspSeq`, `Papers.arxiv_2003_12637.sspOutput`,
  `Papers.arxiv_2003_12637.convergesToLocalMin_sspSeq`,
  `Papers.arxiv_2003_12637.isSSPLocalMin_sspOutput`,
  `Papers.arxiv_2003_12637.sspOutput_le`: Definition 2 and Narasimhan–Bilmes SSP modular lower
  bound, submodular subproblem property, finite stabilization, and local optimality (recalled from
  `PaperLib.Optimization.Combinatorial.SubmodularSupermodular`).
- `Papers.arxiv_2003_12637.dsStep`, `Papers.arxiv_2003_12637.dsIter`,
  `Papers.arxiv_2003_12637.dsTerminationIndex`, `Papers.arxiv_2003_12637.dsSelect`,
  `Papers.arxiv_2003_12637.exists_dsIter_feasible`,
  `Papers.arxiv_2003_12637.expectedGainClosedForm_dsSelect_ge`,
  `Papers.arxiv_2003_12637.dsSelect_isSSPLocalMin_last`,
  `Papers.arxiv_2003_12637.exists_dsTerminationIndex_gt_card`,
  `Papers.arxiv_2003_12637.exists_dsSelect_not_isSSPLocalMin_post`,
  `Papers.arxiv_2003_12637.suboptimalityRatio_dsSelect_ge_one`: DoS algorithm (Algorithm 3) finite
  termination, regularized local optimality, two-agent examples for iteration counts and
  multiplier indexing, and suboptimality ratio $\mathrm{SR} \ge 1$.

## Source correspondence

- `main_results_conf.tex` (Section V-D: Definition 1 at lines 134–136, Theorem 2 at
  lines 138–141, Definition 2 at lines 145–147, Algorithm 3 at lines 160–172, Equations
  (12)–(14)): supermodularity, SSP convergence, and DoS termination and local optimality.
- `appendices.tex` (lines 244–266): marginal-return formulas for Theorem 2.
- `simulations_conf.tex` (Section VI-A, lines 13–17): suboptimality ratio lower bound
  $\mathrm{SR} \ge 1$.

## Formalization Notes

In Algorithm 3 (`main_results_conf.tex:165-169`), $k$ and $\lambda_k = \alpha \lambda_{k-1}$ are
updated after `SSP`, so when $k^\star \ge 1$ iterations execute, the output is locally optimal for
the pre-increment multiplier $\lambda_{k^\star - 1}$ (`dsSelect_isSSPLocalMin_last`), whereas
Equation (14) (`main_results_conf.tex:177-180`) writes $\lambda_{k^\star}$;
`exists_dsSelect_not_isSSPLocalMin_post` constructs an $N = 2$ instance where `IsSSPLocalMin`
fails at the post-increment multiplier $\lambda_{k^\star}$. See `README.md`
(`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2003_12637

open scoped BigOperators

/-! ### 1. Definition 1: Submodular and Supermodular Set Functions -/

section SubmodularSupermodular

variable {ι K : Type*} [DecidableEq ι] [AddCommGroup K] [PartialOrder K] [IsOrderedAddMonoid K]

/-- A set function $f : \mathrm{Finset}\,\iota \to K$ is submodular if and only if
$f(Y \cup \{e\}) - f(Y) \le f(X \cup \{e\}) - f(X)$ whenever $X \subseteq Y$ and $e \notin Y$. -/
theorem isSubmodular_iff_insert_sub {f : Finset ι → K} :
    TauCeti.IsSubmodular f ↔
      ∀ ⦃X Y : Finset ι⦄, X ⊆ Y → ∀ ⦃e : ι⦄, e ∉ Y →
        f (insert e Y) - f Y ≤ f (insert e X) - f X := by
  rw [isSubmodular_iff_marginalReturn_antitone]
  simp only [marginalReturn_def]

/-- A set function $f : \mathrm{Finset}\,\iota \to K$ is supermodular if and only if its
marginal returns are monotone with respect to subset inclusion outside the larger set. -/
theorem isSupermodular_iff_marginalReturn_monotone {f : Finset ι → K} :
    PaperLib.Optimization.PseudoBoolean.IsSupermodular f ↔
      ∀ ⦃X Y : Finset ι⦄, X ⊆ Y → ∀ ⦃e : ι⦄, e ∉ Y →
        marginalReturn f e X ≤ marginalReturn f e Y := by
  rw [← PaperLib.Optimization.PseudoBoolean.isSubmodular_neg_iff,
    isSubmodular_iff_marginalReturn_antitone]
  refine forall₂_congr fun X Y ↦ imp_congr_right fun _ ↦ forall₂_congr fun e _ ↦ ?_
  have hneg : (-f) = fun T ↦ -f T := rfl
  rw [hneg, marginalReturn_neg, marginalReturn_neg, neg_le_neg_iff]

/-- A set function $f : \mathrm{Finset}\,\iota \to K$ is supermodular if and only if
$f(X \cup \{e\}) - f(X) \le f(Y \cup \{e\}) - f(Y)$ whenever $X \subseteq Y$ and $e \notin Y$. -/
theorem isSupermodular_iff_insert_sub {f : Finset ι → K} :
    PaperLib.Optimization.PseudoBoolean.IsSupermodular f ↔
      ∀ ⦃X Y : Finset ι⦄, X ⊆ Y → ∀ ⦃e : ι⦄, e ∉ Y →
        f (insert e X) - f X ≤ f (insert e Y) - f Y := by
  rw [isSupermodular_iff_marginalReturn_monotone]
  simp only [marginalReturn_def]

/-- A set function $f : \mathrm{Finset}\,\iota \to K$ is supermodular if and only if $-f$ is
submodular. -/
theorem isSupermodular_iff_submodular_neg {f : Finset ι → K} :
    PaperLib.Optimization.PseudoBoolean.IsSupermodular f ↔ TauCeti.IsSubmodular (fun S ↦ -f S) :=
  PaperLib.Optimization.PseudoBoolean.isSubmodular_neg_iff.symm

end SubmodularSupermodular

/-! ### 2. Theorem 2: Supermodularity of Expected Gain and Gain Variance -/

section SupermodularityTheorem

private lemma erase_insert_of_ne {ι : Type*} [DecidableEq ι] {e i : ι} (hei : i ≠ e)
    (S : Finset ι) : (insert e S).erase i = insert e (S.erase i) := by
  ext x
  simp only [Finset.mem_erase, Finset.mem_insert]
  constructor
  · rintro ⟨hxi, rfl | hxS⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨hxi, hxS⟩
  · rintro (rfl | ⟨hxi, hxS⟩)
    · exact ⟨hei.symm, Or.inl rfl⟩
    · exact ⟨hxi, Or.inr hxS⟩

/-- Exact marginal return of the closed-form expected beamforming gain upon inserting $e \notin S$:
$\mathbb{E}[\overline{G}(S \cup \{e\})] - \mathbb{E}[\overline{G}(S)] =
1 + 2 \sqrt{\exp(-\gamma_e)} \sum_{i \in S} \sqrt{\exp(-\gamma_i)}$. -/
theorem marginalReturn_expectedGainClosedForm {ι : Type*} [DecidableEq ι] (γ : ι → ℝ)
    {e : ι} {S : Finset ι} (he : e ∉ S) :
    marginalReturn (expectedGainClosedForm γ) e S =
      1 + 2 * √(Real.exp (-γ e)) * ∑ i ∈ S, √(Real.exp (-γ i)) := by
  rw [marginalReturn_def, expectedGainClosedForm_def, expectedGainClosedForm_def,
    Finset.card_insert_of_notMem he, Nat.cast_add, Nat.cast_one,
    Finset.sum_insert he, Finset.erase_insert he]
  have hrest :
      (∑ i ∈ S, ∑ j ∈ (insert e S).erase i, √(Real.exp (-γ i) * Real.exp (-γ j))) =
        (∑ i ∈ S, √(Real.exp (-γ i) * Real.exp (-γ e))) +
          ∑ i ∈ S, ∑ j ∈ S.erase i, √(Real.exp (-γ i) * Real.exp (-γ j)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hei : i ≠ e := fun h ↦ he (h ▸ hi)
    have he_er : e ∉ S.erase i := fun h ↦ he (Finset.erase_subset i S h)
    rw [erase_insert_of_ne hei S, Finset.sum_insert he_er]
  have hsqrt1 :
      (∑ j ∈ S, √(Real.exp (-γ e) * Real.exp (-γ j))) =
        √(Real.exp (-γ e)) * ∑ j ∈ S, √(Real.exp (-γ j)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Real.sqrt_mul (Real.exp_nonneg _)]
  have hsqrt2 :
      (∑ i ∈ S, √(Real.exp (-γ i) * Real.exp (-γ e))) =
        √(Real.exp (-γ e)) * ∑ i ∈ S, √(Real.exp (-γ i)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_comm (Real.exp (-γ i)), Real.sqrt_mul (Real.exp_nonneg _)]
  rw [hrest, hsqrt1, hsqrt2]
  ring

private lemma sum_pairDiff_insert {ι : Type*} [DecidableEq ι] (γ : ι → ℝ) {e : ι}
    {S : Finset ι} (he : e ∉ S) :
    (∑ i ∈ insert e S, ∑ j ∈ (insert e S).erase i,
        (1 - Real.exp (-γ i) * Real.exp (-γ j)) ^ 2) =
      (∑ i ∈ S, ∑ j ∈ S.erase i, (1 - Real.exp (-γ i) * Real.exp (-γ j)) ^ 2) +
        2 * ∑ i ∈ S, (1 - Real.exp (-γ e) * Real.exp (-γ i)) ^ 2 := by
  rw [Finset.sum_insert he, Finset.erase_insert he]
  have hrest :
      (∑ i ∈ S, ∑ j ∈ (insert e S).erase i, (1 - Real.exp (-γ i) * Real.exp (-γ j)) ^ 2) =
        (∑ i ∈ S, (1 - Real.exp (-γ i) * Real.exp (-γ e)) ^ 2) +
          ∑ i ∈ S, ∑ j ∈ S.erase i, (1 - Real.exp (-γ i) * Real.exp (-γ j)) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hei : i ≠ e := fun h ↦ he (h ▸ hi)
    have he_er : e ∉ S.erase i := fun h ↦ he (Finset.erase_subset i S h)
    rw [erase_insert_of_ne hei S, Finset.sum_insert he_er]
  have hsym :
      (∑ i ∈ S, (1 - Real.exp (-γ i) * Real.exp (-γ e)) ^ 2) =
        ∑ i ∈ S, (1 - Real.exp (-γ e) * Real.exp (-γ i)) ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm (Real.exp (-γ i))]
  rw [hrest, hsym]
  ring

private lemma sum_triple_insert {ι : Type*} [DecidableEq ι] (γ : ι → ℝ) {e : ι}
    {S : Finset ι} (he : e ∉ S) :
    (∑ i ∈ insert e S, ∑ j ∈ (insert e S).erase i,
        ∑ k ∈ ((insert e S).erase i).erase j,
          (1 - Real.exp (-γ i)) ^ 2 * √(Real.exp (-γ j) * Real.exp (-γ k))) =
      (∑ i ∈ S, ∑ j ∈ S.erase i, ∑ k ∈ (S.erase i).erase j,
          (1 - Real.exp (-γ i)) ^ 2 * √(Real.exp (-γ j) * Real.exp (-γ k))) +
        (1 - Real.exp (-γ e)) ^ 2 *
          ∑ i ∈ S, ∑ j ∈ S.erase i, √(Real.exp (-γ i) * Real.exp (-γ j)) +
        2 * √(Real.exp (-γ e)) *
          ∑ i ∈ S, ∑ j ∈ S.erase i, (1 - Real.exp (-γ i)) ^ 2 * √(Real.exp (-γ j)) := by
  rw [Finset.sum_insert he, Finset.erase_insert he]
  have hfirst :
      (∑ j ∈ S, ∑ k ∈ S.erase j,
          (1 - Real.exp (-γ e)) ^ 2 * √(Real.exp (-γ j) * Real.exp (-γ k))) =
        (1 - Real.exp (-γ e)) ^ 2 *
          ∑ j ∈ S, ∑ k ∈ S.erase j, √(Real.exp (-γ j) * Real.exp (-γ k)) := by
    simp only [← Finset.mul_sum]
  have hrest :
      (∑ i ∈ S, ∑ j ∈ (insert e S).erase i, ∑ k ∈ ((insert e S).erase i).erase j,
          (1 - Real.exp (-γ i)) ^ 2 * √(Real.exp (-γ j) * Real.exp (-γ k))) =
        (∑ i ∈ S, 2 * √(Real.exp (-γ e)) *
          ∑ j ∈ S.erase i, (1 - Real.exp (-γ i)) ^ 2 * √(Real.exp (-γ j))) +
        ∑ i ∈ S, ∑ j ∈ S.erase i, ∑ k ∈ (S.erase i).erase j,
          (1 - Real.exp (-γ i)) ^ 2 * √(Real.exp (-γ j) * Real.exp (-γ k)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hei : i ≠ e := fun h ↦ he (h ▸ hi)
    have he_er : e ∉ S.erase i := fun h ↦ he (Finset.erase_subset i S h)
    rw [erase_insert_of_ne hei S, Finset.sum_insert he_er,
      Finset.erase_insert he_er]
    have h2a :
        (∑ k ∈ S.erase i,
            (1 - Real.exp (-γ i)) ^ 2 * √(Real.exp (-γ e) * Real.exp (-γ k))) =
          √(Real.exp (-γ e)) *
            ∑ k ∈ S.erase i, (1 - Real.exp (-γ i)) ^ 2 * √(Real.exp (-γ k)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Real.sqrt_mul (Real.exp_nonneg _)]
      ring
    have h2b :
        (∑ j ∈ S.erase i, ∑ k ∈ (insert e (S.erase i)).erase j,
            (1 - Real.exp (-γ i)) ^ 2 * √(Real.exp (-γ j) * Real.exp (-γ k))) =
          (√(Real.exp (-γ e)) *
            ∑ j ∈ S.erase i, (1 - Real.exp (-γ i)) ^ 2 * √(Real.exp (-γ j))) +
          ∑ j ∈ S.erase i, ∑ k ∈ (S.erase i).erase j,
            (1 - Real.exp (-γ i)) ^ 2 * √(Real.exp (-γ j) * Real.exp (-γ k)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hej : j ≠ e := fun h ↦ he_er (h ▸ hj)
      have he_er2 : e ∉ (S.erase i).erase j := fun h ↦ he_er (Finset.erase_subset j _ h)
      rw [erase_insert_of_ne hej (S.erase i), Finset.sum_insert he_er2]
      congr 1
      rw [mul_comm (Real.exp (-γ j)), Real.sqrt_mul (Real.exp_nonneg _)]
      ring
    rw [h2a, h2b]
    ring
  rw [hfirst, hrest, ← Finset.mul_sum]
  ring

/-- Exact marginal return of the closed-form beamforming-gain variance upon inserting
$e \notin S$. -/
theorem marginalReturn_varianceGainClosedForm {ι : Type*} [DecidableEq ι] (γ : ι → ℝ)
    {e : ι} {S : Finset ι} (he : e ∉ S) :
    marginalReturn (varianceGainClosedForm γ) e S =
      2 * ∑ i ∈ S, (1 - Real.exp (-γ e) * Real.exp (-γ i)) ^ 2 +
        2 * (1 - Real.exp (-γ e)) ^ 2 *
          ∑ i ∈ S, ∑ j ∈ S.erase i, √(Real.exp (-γ i) * Real.exp (-γ j)) +
        4 * √(Real.exp (-γ e)) *
          ∑ i ∈ S, ∑ j ∈ S.erase i, (1 - Real.exp (-γ i)) ^ 2 * √(Real.exp (-γ j)) := by
  rw [marginalReturn_def, varianceGainClosedForm_def, varianceGainClosedForm_def,
    sum_pairDiff_insert γ he, sum_triple_insert γ he]
  ring

/-- The closed-form expected beamforming gain $\mathbb{E}[\overline{G}(S)]$ is supermodular on
$\mathrm{Finset}\,\iota$. -/
theorem isSupermodular_expectedGainClosedForm {ι : Type*} [DecidableEq ι] (γ : ι → ℝ) :
    PaperLib.Optimization.PseudoBoolean.IsSupermodular (expectedGainClosedForm γ) := by
  rw [isSupermodular_iff_marginalReturn_monotone]
  intro X Y hXY e heY
  have heX : e ∉ X := fun h ↦ heY (hXY h)
  rw [marginalReturn_expectedGainClosedForm γ heX, marginalReturn_expectedGainClosedForm γ heY]
  have hsum : (∑ i ∈ X, √(Real.exp (-γ i))) ≤ ∑ i ∈ Y, √(Real.exp (-γ i)) :=
    Finset.sum_le_sum_of_subset_of_nonneg hXY fun _ _ _ ↦ Real.sqrt_nonneg _
  have hmul : 0 ≤ 2 * √(Real.exp (-γ e)) := mul_nonneg zero_le_two (Real.sqrt_nonneg _)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum hmul)

/-- The closed-form beamforming-gain variance $\mathrm{Var}(\overline{G}(S))$ is supermodular on
$\mathrm{Finset}\,\iota$. -/
theorem isSupermodular_varianceGainClosedForm {ι : Type*} [DecidableEq ι] (γ : ι → ℝ) :
    PaperLib.Optimization.PseudoBoolean.IsSupermodular (varianceGainClosedForm γ) := by
  rw [isSupermodular_iff_marginalReturn_monotone]
  intro X Y hXY e heY
  have heX : e ∉ X := fun h ↦ heY (hXY h)
  rw [marginalReturn_varianceGainClosedForm γ heX, marginalReturn_varianceGainClosedForm γ heY]
  have h1 :
      (∑ i ∈ X, (1 - Real.exp (-γ e) * Real.exp (-γ i)) ^ 2) ≤
        ∑ i ∈ Y, (1 - Real.exp (-γ e) * Real.exp (-γ i)) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hXY fun _ _ _ ↦ sq_nonneg _
  have h2 :
      (∑ i ∈ X, ∑ j ∈ X.erase i, √(Real.exp (-γ i) * Real.exp (-γ j))) ≤
        ∑ i ∈ Y, ∑ j ∈ Y.erase i, √(Real.exp (-γ i) * Real.exp (-γ j)) := by
    refine le_trans (Finset.sum_le_sum fun i _ ↦
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset_erase i hXY)
        fun _ _ _ ↦ Real.sqrt_nonneg _) ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg hXY
      fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _
  have h3 :
      (∑ i ∈ X, ∑ j ∈ X.erase i, (1 - Real.exp (-γ i)) ^ 2 * √(Real.exp (-γ j))) ≤
        ∑ i ∈ Y, ∑ j ∈ Y.erase i, (1 - Real.exp (-γ i)) ^ 2 * √(Real.exp (-γ j)) := by
    refine le_trans (Finset.sum_le_sum fun i _ ↦
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset_erase i hXY)
        fun _ _ _ ↦ mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)) ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg hXY
      fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)
  refine add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left h1 zero_le_two)
    (mul_le_mul_of_nonneg_left h2 (mul_nonneg zero_le_two (sq_nonneg _))))
    (mul_le_mul_of_nonneg_left h3 (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)))

open MeasureTheory ProbabilityTheory in
/-- Measure-theoretic Theorem 2 (expected gain): in the 3D Gaussian localization model, the
expected nominal beamforming gain $S \mapsto \mathbb{E}[\overline{G}(S)]$ is supermodular on
$\mathrm{Finset}\,\iota$. -/
theorem isSupermodular_integral_nominalBeamformingGain {Ω ι : Type*} [MeasurableSpace Ω]
    [DecidableEq ι] {P : Measure Ω} {r : ι → Ω → EuclideanSpace ℝ (Fin 3)}
    {μ : ι → EuclideanSpace ℝ (Fin 3)} {covMat : ι → Matrix (Fin 3) (Fin 3) ℝ}
    {r_c : EuclideanSpace ℝ (Fin 3)} {lam_c : ℝ} (η : ι → ℝ)
    (hr : ∀ i, HasLaw (r i) (multivariateGaussian (μ i) (covMat i)) P)
    (hind : iIndepFun r P) (hcov : ∀ i, (covMat i).PosSemidef)
    (hrc : r_c ≠ 0) (hlam : lam_c ≠ 0) :
    PaperLib.Optimization.PseudoBoolean.IsSupermodular
      (fun S ↦ ∫ ω, nominalBeamformingGain S (fun i ↦ unwrappedPhaseMean r_c lam_c (μ i))
        (fun i ω ↦ phaseOffset r_c lam_c (r i ω)) η ω ∂P) := by
  have heq :
      (fun S : Finset ι ↦
        ∫ ω, nominalBeamformingGain S (fun i ↦ unwrappedPhaseMean r_c lam_c (μ i))
          (fun i ω ↦ phaseOffset r_c lam_c (r i ω)) η ω ∂P) =
        expectedGainClosedForm (fun i ↦ effectiveError r_c lam_c (covMat i)) :=
    funext fun S ↦ integral_nominalBeamformingGain_eq η S hr hind hcov hrc hlam
  rw [heq]
  exact isSupermodular_expectedGainClosedForm _

open MeasureTheory ProbabilityTheory in
/-- Measure-theoretic Theorem 2 (gain variance): in the 3D Gaussian localization model, the
nominal beamforming gain variance $S \mapsto \mathrm{Var}(\overline{G}(S))$ is supermodular on
$\mathrm{Finset}\,\iota$. -/
theorem isSupermodular_variance_nominalBeamformingGain {Ω ι : Type*} [MeasurableSpace Ω]
    [DecidableEq ι] {P : Measure Ω} {r : ι → Ω → EuclideanSpace ℝ (Fin 3)}
    {μ : ι → EuclideanSpace ℝ (Fin 3)} {covMat : ι → Matrix (Fin 3) (Fin 3) ℝ}
    {r_c : EuclideanSpace ℝ (Fin 3)} {lam_c : ℝ} (η : ι → ℝ)
    (hr : ∀ i, HasLaw (r i) (multivariateGaussian (μ i) (covMat i)) P)
    (hind : iIndepFun r P) (hcov : ∀ i, (covMat i).PosSemidef)
    (hrc : r_c ≠ 0) (hlam : lam_c ≠ 0) :
    PaperLib.Optimization.PseudoBoolean.IsSupermodular
      (fun S ↦ variance (nominalBeamformingGain S (fun i ↦ unwrappedPhaseMean r_c lam_c (μ i))
        (fun i ω ↦ phaseOffset r_c lam_c (r i ω)) η) P) := by
  have heq :
      (fun S : Finset ι ↦
        variance (nominalBeamformingGain S (fun i ↦ unwrappedPhaseMean r_c lam_c (μ i))
          (fun i ω ↦ phaseOffset r_c lam_c (r i ω)) η) P) =
        varianceGainClosedForm (fun i ↦ effectiveError r_c lam_c (covMat i)) :=
    funext fun S ↦ variance_nominalBeamformingGain_eq η S hr hind hcov hrc hlam
  rw [heq]
  exact isSupermodular_varianceGainClosedForm _

/-- Negated closed-form expected gain $-\mathbb{E}[\overline{G}(S)]$ is submodular. -/
theorem isSubmodular_neg_expectedGainClosedForm {ι : Type*} [DecidableEq ι] (γ : ι → ℝ) :
    TauCeti.IsSubmodular (fun S ↦ -expectedGainClosedForm γ S) :=
  isSupermodular_iff_submodular_neg.mp (isSupermodular_expectedGainClosedForm γ)

/-- Any nonnegative-scaled negated expected gain $-c \mathbb{E}[\overline{G}(S)]$ is
submodular. -/
theorem isSubmodular_neg_mul_expectedGainClosedForm {ι : Type*} [DecidableEq ι] (γ : ι → ℝ)
    {c : ℝ} (hc : 0 ≤ c) :
    TauCeti.IsSubmodular (fun S ↦ -(c * expectedGainClosedForm γ S)) := by
  have hsup :
      PaperLib.Optimization.PseudoBoolean.IsSupermodular
        (fun S ↦ c * expectedGainClosedForm γ S) :=
    (isSupermodular_expectedGainClosedForm γ).smul_of_nonneg hc
  exact isSupermodular_iff_submodular_neg.mp hsup

/-- Negated closed-form beamforming-gain variance $-\mathrm{Var}(\overline{G}(S))$ is
submodular. -/
theorem isSubmodular_neg_varianceGainClosedForm {ι : Type*} [DecidableEq ι] (γ : ι → ℝ) :
    TauCeti.IsSubmodular (fun S ↦ -varianceGainClosedForm γ S) :=
  isSupermodular_iff_submodular_neg.mp (isSupermodular_varianceGainClosedForm γ)

end SupermodularityTheorem

/-! ### 3. Definition 2 and Narasimhan–Bilmes (2005) SSP -/

section SSP

/-- Convergence of a sequence $\{S_t\}_{t \in \mathbb{N}}$ of finite subsets to a local minimum
of $\phi : \mathrm{Finset}\,\iota \to \mathbb{R}$: the sequence is monotonically nonincreasing
in $\phi$ and eventually constant in objective value. -/
abbrev ConvergesToLocalMin {ι : Type*} (φ : Finset ι → ℝ) (S : ℕ → Finset ι) : Prop :=
  Optimization.Combinatorial.ConvergesToLocalMin φ S

/-- Definitional equality for `ConvergesToLocalMin`. -/
theorem convergesToLocalMin_def {ι : Type*} (φ : Finset ι → ℝ) (S : ℕ → Finset ι) :
    ConvergesToLocalMin φ S =
      ((∃ M : ℕ, ∀ m n, M ≤ m → M ≤ n → φ (S m) = φ (S n)) ∧
        (∀ k l, l ≤ k → φ (S k) ≤ φ (S l))) :=
  Optimization.Combinatorial.convergesToLocalMin_def φ S

/-- Characterization of `ConvergesToLocalMin`. -/
theorem convergesToLocalMin_iff {ι : Type*} {φ : Finset ι → ℝ} {S : ℕ → Finset ι} :
    ConvergesToLocalMin φ S ↔
      (∃ M : ℕ, ∀ m n, M ≤ m → M ≤ n → φ (S m) = φ (S n)) ∧
        (∀ k l, l ≤ k → φ (S k) ≤ φ (S l)) :=
  Optimization.Combinatorial.convergesToLocalMin_iff

/-- Enumeration $\sigma_S : \mathrm{Fin}\,|\iota| \simeq \iota$ placing all elements of $S$ before
all elements outside $S$. -/
noncomputable abbrev sspPerm {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι) :
    Fin (Fintype.card ι) ≃ ι :=
  Optimization.Combinatorial.sspPerm S

/-- `sspPerm S` orders the indicator of $S$ antitonely. -/
theorem sspPerm_antitone {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι) :
    Antitone ((fun e : ι ↦ if e ∈ S then (1 : ℤ) else 0) ∘ sspPerm S) :=
  Optimization.Combinatorial.sspPerm_antitone S

/-- The prefix of length $|S|$ along `sspPerm S` equals $S$. -/
theorem exists_chainPrefix_sspPerm_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι) :
    ∃ hk : S.card < Fintype.card ι + 1, chainPrefix (sspPerm S) ⟨S.card, hk⟩ = S :=
  Optimization.Combinatorial.exists_chainPrefix_sspPerm_eq S

/-- Narasimhan–Bilmes modular approximation
$m_S(T) = g(\emptyset) + \sum_{e \in T} x_e^{g, \sigma_S}$ of a submodular function $g$ at $S$. -/
noncomputable abbrev sspModularApprox {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : Finset ι → ℝ) (S T : Finset ι) : ℝ :=
  Optimization.Combinatorial.sspModularApprox g S T

/-- Definitional formula for `sspModularApprox`. -/
theorem sspModularApprox_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : Finset ι → ℝ) (S T : Finset ι) :
    sspModularApprox g S T = g ∅ + ∑ e ∈ T, greedyVec (fun U ↦ g U - g ∅) (sspPerm S) e :=
  Optimization.Combinatorial.sspModularApprox_def g S T

/-- Pointwise evaluation of `sspModularApprox`. -/
theorem sspModularApprox_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : Finset ι → ℝ) (S T : Finset ι) :
    sspModularApprox g S T = g ∅ + ∑ e ∈ T, greedyVec (fun U ↦ g U - g ∅) (sspPerm S) e :=
  Optimization.Combinatorial.sspModularApprox_apply g S T

/-- For any submodular function $g$, its modular approximation $m_S$ is a global lower bound:
$m_S(T) \le g(T)$ for all $T$. -/
theorem sspModularApprox_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g : Finset ι → ℝ} (hg : TauCeti.IsSubmodular g) (S T : Finset ι) :
    sspModularApprox g S T ≤ g T :=
  Optimization.Combinatorial.sspModularApprox_le hg S T

/-- The modular approximation $m_S$ is tight at $S$: $m_S(S) = g(S)$. -/
theorem sspModularApprox_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : Finset ι → ℝ) (S : Finset ι) :
    sspModularApprox g S S = g S :=
  Optimization.Combinatorial.sspModularApprox_eq g S

/-- The modular approximation $m_S$ equals $g(\Omega)$ on the full ground set `Finset.univ`. -/
theorem sspModularApprox_univ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : Finset ι → ℝ) (S : Finset ι) :
    sspModularApprox g S Finset.univ = g Finset.univ :=
  Optimization.Combinatorial.sspModularApprox_univ g S

/-- Submodularity of $g$ yields an $S$-independent marginal-difference lower bound on
`sspModularApprox g S Finset.univ`. -/
theorem sspModularApprox_ge_sdiff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g : Finset ι → ℝ} (hg : TauCeti.IsSubmodular g) (S : Finset ι) :
    g ∅ + ∑ e : ι, (g Finset.univ - g (Finset.univ.erase e)) ≤
      sspModularApprox g S Finset.univ :=
  Optimization.Combinatorial.sspModularApprox_ge_sdiff hg S

/-- A subset $S$ is an SSP local minimum for minimizing $f - g$ if $S$ minimizes the modular
upper bound $T \mapsto f(T) - m_S(T)$. -/
abbrev IsSSPLocalMin {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f g : Finset ι → ℝ) (S : Finset ι) : Prop :=
  Optimization.Combinatorial.IsSSPLocalMin f g S

/-- Definitional equality for `IsSSPLocalMin`. -/
theorem isSSPLocalMin_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f g : Finset ι → ℝ) (S : Finset ι) :
    IsSSPLocalMin f g S =
      (∀ T : Finset ι, f S - sspModularApprox g S S ≤ f T - sspModularApprox g S T) :=
  Optimization.Combinatorial.isSSPLocalMin_def f g S

/-- Characterization of `IsSSPLocalMin`. -/
theorem isSSPLocalMin_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f g : Finset ι → ℝ} {S : Finset ι} :
    IsSSPLocalMin f g S ↔
      ∀ T : Finset ι, f S - sspModularApprox g S S ≤ f T - sspModularApprox g S T :=
  Optimization.Combinatorial.isSSPLocalMin_iff

/-- Whenever $f$ is submodular, the SSP subproblem $T \mapsto f(T) - m_S(T)$ is submodular. -/
theorem isSubmodular_sub_sspModularApprox {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : Finset ι → ℝ} (hf : TauCeti.IsSubmodular f) (g : Finset ι → ℝ) (S : Finset ι) :
    TauCeti.IsSubmodular (fun T ↦ f T - sspModularApprox g S T) :=
  Optimization.Combinatorial.isSubmodular_sub_sspModularApprox hf g S

/-- Global minimizer of the SSP subproblem $T \mapsto f(T) - m_S(T)$ over all finite subsets
of $\iota$. -/
noncomputable abbrev sspMinimizer {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f g : Finset ι → ℝ) (S : Finset ι) : Finset ι :=
  Optimization.Combinatorial.sspMinimizer f g S

/-- `sspMinimizer f g S` minimizes $T \mapsto f(T) - m_S(T)$ over all $T$. -/
theorem sspMinimizer_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f g : Finset ι → ℝ) (S T : Finset ι) :
    f (sspMinimizer f g S) - sspModularApprox g S (sspMinimizer f g S) ≤
      f T - sspModularApprox g S T :=
  Optimization.Combinatorial.sspMinimizer_le f g S T

/-- One iteration of the Narasimhan–Bilmes SSP: stays at $S$ if `IsSSPLocalMin f g S` already
holds, otherwise updates to a global minimizer of $T \mapsto f(T) - m_S(T)$. -/
noncomputable abbrev sspStep {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f g : Finset ι → ℝ) (S : Finset ι) : Finset ι :=
  Optimization.Combinatorial.sspStep f g S

/-- Definitional formula for `sspStep`. -/
theorem sspStep_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f g : Finset ι → ℝ) (S : Finset ι) :
    sspStep f g S =
      @ite (Finset ι) (IsSSPLocalMin f g S) (Classical.propDecidable _)
        S (sspMinimizer f g S) :=
  Optimization.Combinatorial.sspStep_def f g S

/-- At an SSP local minimum $S$, `sspStep f g S = S`. -/
theorem sspStep_of_isSSPLocalMin {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f g : Finset ι → ℝ} {S : Finset ι} (hS : IsSSPLocalMin f g S) :
    sspStep f g S = S :=
  Optimization.Combinatorial.sspStep_of_isSSPLocalMin hS

/-- Away from an SSP local minimum, when $g$ is submodular, `sspStep` strictly decreases
$f - g$. -/
theorem sspStep_lt_of_not_isSSPLocalMin {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Finset ι → ℝ) {g : Finset ι → ℝ} (hg : TauCeti.IsSubmodular g) {S : Finset ι}
    (hS : ¬ IsSSPLocalMin f g S) :
    f (sspStep f g S) - g (sspStep f g S) < f S - g S :=
  Optimization.Combinatorial.sspStep_lt_of_not_isSSPLocalMin f hg hS

/-- Iterated SSP sequence $S_t$ starting from initial subset $S_0$. -/
noncomputable abbrev sspSeq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f g : Finset ι → ℝ) (S₀ : Finset ι) : ℕ → Finset ι :=
  Optimization.Combinatorial.sspSeq f g S₀

/-- Base case of `sspSeq` at time $0$. -/
theorem sspSeq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f g : Finset ι → ℝ) (S₀ : Finset ι) :
    sspSeq f g S₀ 0 = S₀ :=
  Optimization.Combinatorial.sspSeq_zero f g S₀

/-- Recursive step of `sspSeq` at time $t + 1$. -/
theorem sspSeq_succ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f g : Finset ι → ℝ) (S₀ : Finset ι) (t : ℕ) :
    sspSeq f g S₀ (t + 1) = sspStep f g (sspSeq f g S₀ t) :=
  Optimization.Combinatorial.sspSeq_succ f g S₀ t

/-- Finite-horizon SSP output $S_K$ at $K = 2^{|\iota|} = |\mathrm{Finset}\,\iota|$. -/
noncomputable abbrev sspOutput {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f g : Finset ι → ℝ) (S₀ : Finset ι) : Finset ι :=
  Optimization.Combinatorial.sspOutput f g S₀

/-- Definitional formula for `sspOutput`. -/
theorem sspOutput_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f g : Finset ι → ℝ) (S₀ : Finset ι) :
    sspOutput f g S₀ = sspSeq f g S₀ (Fintype.card (Finset ι)) :=
  Optimization.Combinatorial.sspOutput_def f g S₀

/-- The SSP output `sspOutput f g S₀` is always an SSP local minimum of $f - g$ whenever $g$ is
submodular (and in particular whenever both $f$ and $g$ are submodular). -/
theorem isSSPLocalMin_sspOutput {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Finset ι → ℝ) {g : Finset ι → ℝ} (hg : TauCeti.IsSubmodular g) (S₀ : Finset ι) :
    IsSSPLocalMin f g (sspOutput f g S₀) :=
  Optimization.Combinatorial.isSSPLocalMin_sspOutput f hg S₀

/-- The SSP sequence `{S_t}_{t ∈ ℕ}` converges to a local minimum of $f - g$ in the sense of
Definition 2 whenever $g$ is submodular. -/
theorem convergesToLocalMin_sspSeq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Finset ι → ℝ) {g : Finset ι → ℝ} (hg : TauCeti.IsSubmodular g) (S₀ : Finset ι) :
    ConvergesToLocalMin (fun T ↦ f T - g T) (sspSeq f g S₀) :=
  Optimization.Combinatorial.convergesToLocalMin_sspSeq f hg S₀

/-- The SSP output does not increase the difference objective $f - g$ relative to the initial
subset $S_0$. -/
theorem sspOutput_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Finset ι → ℝ) {g : Finset ι → ℝ} (hg : TauCeti.IsSubmodular g) (S₀ : Finset ι) :
    f (sspOutput f g S₀) - g (sspOutput f g S₀) ≤ f S₀ - g S₀ :=
  Optimization.Combinatorial.sspOutput_le f hg S₀

end SSP

/-! ### 4. Algorithm 3 (DoS), Finite Termination, Local Optimality, and Suboptimality Ratio -/

section DSAlgorithm

/-- One iteration step of Algorithm 3 (DoS): given current state `(S, lam)`, runs SSP on
`(-lam * E[G(·)], -Var(G(·)))` starting from `S` and updates the multiplier to `α * lam`. -/
noncomputable def dsStep {ι : Type*} [Fintype ι] [DecidableEq ι]
    (γ : ι → ℝ) (α : ℝ) (st : Finset ι × ℝ) : Finset ι × ℝ :=
  (sspOutput (fun T ↦ -(st.2 * expectedGainClosedForm γ T))
    (fun T ↦ -varianceGainClosedForm γ T) st.1, α * st.2)

/-- Definitional formula for `dsStep`. -/
theorem dsStep_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (γ : ι → ℝ) (α : ℝ) (st : Finset ι × ℝ) :
    dsStep γ α st =
      (sspOutput (fun T ↦ -(st.2 * expectedGainClosedForm γ T))
        (fun T ↦ -varianceGainClosedForm γ T) st.1, α * st.2) := by
  rfl

/-- Iterated DS trajectory starting from `(∅, lam₀)`. -/
noncomputable def dsIter {ι : Type*} [Fintype ι] [DecidableEq ι]
    (γ : ι → ℝ) (lam₀ α : ℝ) : ℕ → Finset ι × ℝ
  | 0 => (∅, lam₀)
  | k + 1 => dsStep γ α (dsIter γ lam₀ α k)

@[simp]
theorem dsIter_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (γ : ι → ℝ) (lam₀ α : ℝ) :
    dsIter γ lam₀ α 0 = (∅, lam₀) := by
  rfl

@[simp]
theorem dsIter_succ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (γ : ι → ℝ) (lam₀ α : ℝ) (k : ℕ) :
    dsIter γ lam₀ α (k + 1) = dsStep γ α (dsIter γ lam₀ α k) := by
  rfl

/-- At step `k`, the regularization multiplier stored in `(dsIter γ lam₀ α k).2` equals
`lam₀ * α ^ k`. -/
@[simp]
theorem dsIter_snd {ι : Type*} [Fintype ι] [DecidableEq ι]
    (γ : ι → ℝ) (lam₀ α : ℝ) (k : ℕ) :
    (dsIter γ lam₀ α k).2 = lam₀ * α ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [dsIter_succ, dsStep_def, ih, pow_succ]
    ring

/-- First iteration index `k : ℕ` at which `(dsIter γ lam₀ α k).1` satisfies the expected
beamforming gain constraint `Γ ≤ expectedGainClosedForm γ S` (totalized to `0` when
infeasible). -/
noncomputable def dsTerminationIndex {ι : Type*} [Fintype ι] [DecidableEq ι]
    (γ : ι → ℝ) (Γ lam₀ α : ℝ) : ℕ := by
  classical
  exact if h : ∃ k : ℕ, Γ ≤ expectedGainClosedForm γ (dsIter γ lam₀ α k).1
    then Nat.find h else 0

/-- Subset returned by Algorithm 3 (DS) at termination. -/
noncomputable def dsSelect {ι : Type*} [Fintype ι] [DecidableEq ι]
    (γ : ι → ℝ) (Γ lam₀ α : ℝ) : Finset ι :=
  (dsIter γ lam₀ α (dsTerminationIndex γ Γ lam₀ α)).1

/-- Definitional formula for `dsSelect`. -/
theorem dsSelect_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (γ : ι → ℝ) (Γ lam₀ α : ℝ) :
    dsSelect γ Γ lam₀ α = (dsIter γ lam₀ α (dsTerminationIndex γ Γ lam₀ α)).1 := by
  rfl

private lemma expectedGainClosedForm_add_one_le_univ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (γ : ι → ℝ) {S : Finset ι} (hS : S ≠ Finset.univ) :
    expectedGainClosedForm γ S + 1 ≤ expectedGainClosedForm γ Finset.univ := by
  have hex : ∃ e : ι, e ∉ S := by
    by_contra h
    push Not at h
    exact hS (Finset.eq_univ_iff_forall.mpr h)
  obtain ⟨e, heS⟩ := hex
  have h1 : expectedGainClosedForm γ S + 1 ≤ expectedGainClosedForm γ (insert e S) := by
    have hm := marginalReturn_expectedGainClosedForm γ heS
    rw [marginalReturn_def] at hm
    have hnonneg : 0 ≤ 2 * √(Real.exp (-γ e)) * ∑ i ∈ S, √(Real.exp (-γ i)) :=
      mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _))
        (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _)
    linarith
  have hsub : insert e S ⊆ Finset.univ := Finset.subset_univ _
  have hcard : ((insert e S).card : ℝ) ≤ (Finset.univ.card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card hsub)
  have hsum :
      (∑ i ∈ insert e S, ∑ j ∈ (insert e S).erase i, √(Real.exp (-γ i) * Real.exp (-γ j))) ≤
        ∑ i ∈ Finset.univ, ∑ j ∈ Finset.univ.erase i, √(Real.exp (-γ i) * Real.exp (-γ j)) := by
    refine le_trans (Finset.sum_le_sum fun i _ ↦
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset_erase i hsub)
        fun _ _ _ ↦ Real.sqrt_nonneg _) ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub
      fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _
  have hmono : expectedGainClosedForm γ (insert e S) ≤ expectedGainClosedForm γ Finset.univ := by
    rw [expectedGainClosedForm_def, expectedGainClosedForm_def]
    exact add_le_add hcard hsum
  exact h1.trans hmono

/-- **Finite termination of Algorithm 3 (DS)**: whenever $\lambda_0 > 0$, $\alpha > 1$, and
the problem is feasible ($\Gamma \le \mathbb{E}[\overline{G}(\Omega)]$), there exists a finite
iteration index $k \in \mathbb{N}$ at which DS produces a feasible subset. -/
theorem exists_dsIter_feasible {ι : Type*} [Fintype ι] [DecidableEq ι]
    (γ : ι → ℝ) {Γ lam₀ α : ℝ} (hlam : 0 < lam₀) (hα : 1 < α)
    (hfeas : Γ ≤ expectedGainClosedForm γ Finset.univ) :
    ∃ k : ℕ, Γ ≤ expectedGainClosedForm γ (dsIter γ lam₀ α k).1 := by
  obtain ⟨k, hk⟩ := exists_nat_gt ((varianceGainClosedForm γ Finset.univ / lam₀ - 1) / (α - 1))
  have hbern : 1 + (k : ℝ) * (α - 1) ≤ α ^ k := by
    have hpow := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ α - 1) k
    have heq : (1 + (α - 1)) ^ k = α ^ k := by ring_nf
    linarith
  have hmul : varianceGainClosedForm γ Finset.univ < lam₀ * α ^ k := by
    have hlt1 : varianceGainClosedForm γ Finset.univ / lam₀ - 1 < (k : ℝ) * (α - 1) :=
      (div_lt_iff₀ (sub_pos.mpr hα)).mp hk
    have hlt2 : varianceGainClosedForm γ Finset.univ / lam₀ < α ^ k := by linarith
    rw [mul_comm]
    exact (div_lt_iff₀ hlam).mp hlt2
  refine ⟨k + 1, ?_⟩
  let S := (dsIter γ lam₀ α (k + 1)).1
  have hloc : IsSSPLocalMin (fun T ↦ -((lam₀ * α ^ k) * expectedGainClosedForm γ T))
      (fun T ↦ -varianceGainClosedForm γ T) S := by
    change IsSSPLocalMin _ _ (dsIter γ lam₀ α (k + 1)).1
    rw [dsIter_succ, dsStep_def, dsIter_snd]
    exact isSSPLocalMin_sspOutput _ (isSubmodular_neg_varianceGainClosedForm γ) _
  have huniv := (isSSPLocalMin_iff.mp hloc) Finset.univ
  have hmodS := sspModularApprox_eq (fun T ↦ -varianceGainClosedForm γ T) S
  have hmodU := sspModularApprox_univ (fun T ↦ -varianceGainClosedForm γ T) S
  rw [hmodS, hmodU] at huniv
  have hVS : 0 ≤ varianceGainClosedForm γ S := varianceGainClosedForm_nonneg γ S
  have hS_eq : S = Finset.univ := by
    by_contra hne
    have hgap := expectedGainClosedForm_add_one_le_univ γ hne
    have hlamk : 0 < lam₀ * α ^ k := mul_pos hlam (pow_pos (by linarith) k)
    have hprod : lam₀ * α ^ k * 1 ≤
        lam₀ * α ^ k * (expectedGainClosedForm γ Finset.univ - expectedGainClosedForm γ S) :=
      mul_le_mul_of_nonneg_left (by linarith) hlamk.le
    linarith
  change Γ ≤ expectedGainClosedForm γ S
  rwa [hS_eq]

/-- Under feasibility ($\Gamma \le \mathbb{E}[\overline{G}(\Omega)]$), $\lambda_0 > 0$, and
$\alpha > 1$, the DS output satisfies the expected beamforming gain constraint. -/
theorem expectedGainClosedForm_dsSelect_ge {ι : Type*} [Fintype ι] [DecidableEq ι]
    (γ : ι → ℝ) {Γ lam₀ α : ℝ} (hlam : 0 < lam₀) (hα : 1 < α)
    (hfeas : Γ ≤ expectedGainClosedForm γ Finset.univ) :
    Γ ≤ expectedGainClosedForm γ (dsSelect γ Γ lam₀ α) := by
  classical
  have hex := exists_dsIter_feasible γ hlam hα hfeas
  rw [dsSelect_def, dsTerminationIndex, dite_eq_left hex]
  exact Nat.find_spec hex

/-- When $\Gamma \le \mathbb{E}[\overline{G}(\emptyset)] = 0$, DS terminates immediately at
index `0` and returns `∅`. -/
theorem dsSelect_eq_empty_of_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (γ : ι → ℝ) {Γ : ℝ} (h0 : Γ ≤ expectedGainClosedForm γ ∅) (lam₀ α : ℝ) :
    dsTerminationIndex γ Γ lam₀ α = 0 ∧ dsSelect γ Γ lam₀ α = ∅ := by
  classical
  have hex : ∃ k : ℕ, Γ ≤ expectedGainClosedForm γ (dsIter γ lam₀ α k).1 := ⟨0, h0⟩
  have hidx : dsTerminationIndex γ Γ lam₀ α = 0 := by
    rw [dsTerminationIndex, dite_eq_left hex, Nat.find_eq_zero]
    exact h0
  exact ⟨hidx, by rw [dsSelect_def, hidx, dsIter_zero]⟩

/-- When $\mathbb{E}[\overline{G}(\emptyset)] < \Gamma$ and the problem is feasible, at least
one DS iteration executes (`0 < dsTerminationIndex γ Γ lam₀ α`). -/
theorem dsTerminationIndex_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    (γ : ι → ℝ) {Γ lam₀ α : ℝ} (hlam : 0 < lam₀) (hα : 1 < α)
    (hfeas : Γ ≤ expectedGainClosedForm γ Finset.univ)
    (hlt : expectedGainClosedForm γ ∅ < Γ) :
    0 < dsTerminationIndex γ Γ lam₀ α := by
  classical
  have hex := exists_dsIter_feasible γ hlam hα hfeas
  rw [dsTerminationIndex, dite_eq_left hex]
  exact Nat.pos_of_ne_zero fun h0 ↦
    hlt.not_ge (by simpa [h0, dsIter_zero] using Nat.find_spec hex)

/-- **Regularized local optimality of Algorithm 3 (DS)**: when at least one DS iteration runs
($\mathbb{E}[\overline{G}(\emptyset)] < \Gamma$), the returned subset is an SSP local minimum
for the regularized objective $\mathrm{Var}(\overline{G}(S)) - \lambda_{k^\star - 1}
\mathbb{E}[\overline{G}(S)]$ using the last executed multiplier
$\lambda_0 \alpha^{k^\star - 1}$. -/
theorem dsSelect_isSSPLocalMin_last {ι : Type*} [Fintype ι] [DecidableEq ι]
    (γ : ι → ℝ) {Γ lam₀ α : ℝ} (hlam : 0 < lam₀) (hα : 1 < α)
    (hfeas : Γ ≤ expectedGainClosedForm γ Finset.univ)
    (hlt : expectedGainClosedForm γ ∅ < Γ) :
    IsSSPLocalMin
      (fun S ↦ -(lam₀ * α ^ (dsTerminationIndex γ Γ lam₀ α - 1) * expectedGainClosedForm γ S))
      (fun S ↦ -varianceGainClosedForm γ S) (dsSelect γ Γ lam₀ α) := by
  have hpos := dsTerminationIndex_pos γ hlam hα hfeas hlt
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  rw [dsSelect_def, hm, Nat.succ_sub_one, dsIter_succ, dsStep_def, dsIter_snd]
  exact isSSPLocalMin_sspOutput _ (isSubmodular_neg_varianceGainClosedForm γ) _

/-- Dichotomy for DS output: either $\Gamma \le 0$ so `dsTerminationIndex = 0` and
`dsSelect = ∅`, or $0 < \text{dsTerminationIndex}$ and `dsSelect` is an SSP local minimum for
the last-executed multiplier $\lambda_0 \alpha^{\text{dsTerminationIndex} - 1}$. -/
theorem dsSelect_termination_or_localMin {ι : Type*} [Fintype ι] [DecidableEq ι]
    (γ : ι → ℝ) {Γ lam₀ α : ℝ} (hlam : 0 < lam₀) (hα : 1 < α)
    (hfeas : Γ ≤ expectedGainClosedForm γ Finset.univ) :
    (Γ ≤ expectedGainClosedForm γ ∅ ∧
        dsTerminationIndex γ Γ lam₀ α = 0 ∧ dsSelect γ Γ lam₀ α = ∅) ∨
      (0 < dsTerminationIndex γ Γ lam₀ α ∧
        IsSSPLocalMin
          (fun S ↦ -(lam₀ * α ^ (dsTerminationIndex γ Γ lam₀ α - 1) * expectedGainClosedForm γ S))
          (fun S ↦ -varianceGainClosedForm γ S) (dsSelect γ Γ lam₀ α)) := by
  rcases le_or_gt Γ (expectedGainClosedForm γ ∅) with hle | hlt
  · exact Or.inl ⟨hle, dsSelect_eq_empty_of_le γ hle lam₀ α⟩
  · exact Or.inr ⟨dsTerminationIndex_pos γ hlam hα hfeas hlt,
      dsSelect_isSSPLocalMin_last γ hlam hα hfeas hlt⟩

private lemma twoAgent_univ_expected (x : ℝ) (γ : Fin 2 → ℝ) (h0 : γ 0 = x) (h1 : γ 1 = x) :
    expectedGainClosedForm γ Finset.univ = 2 + 2 * Real.exp (-x) := by
  rw [expectedGainClosedForm_def, Finset.card_univ, Fintype.card_fin]
  have hsum :
      (∑ i : Fin 2, ∑ j ∈ (Finset.univ : Finset (Fin 2)).erase i,
          √(Real.exp (-γ i) * Real.exp (-γ j))) =
        2 * Real.exp (-x) := by
    rw [Fin.sum_univ_two]
    have he0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
    have he1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
    rw [he0, he1, Finset.sum_singleton, Finset.sum_singleton, h0, h1,
      Real.sqrt_mul_self (Real.exp_nonneg _)]
    ring
  rw [hsum]
  norm_num

private lemma twoAgent_univ_variance (x : ℝ) (γ : Fin 2 → ℝ) (h0 : γ 0 = x) (h1 : γ 1 = x) :
    varianceGainClosedForm γ Finset.univ = 2 * (1 - (Real.exp (-x)) ^ 2) ^ 2 := by
  rw [varianceGainClosedForm_def]
  have he0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have he1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  have htriple :
      (∑ i : Fin 2, ∑ j ∈ (Finset.univ : Finset (Fin 2)).erase i,
          ∑ k ∈ ((Finset.univ : Finset (Fin 2)).erase i).erase j,
            (1 - Real.exp (-γ i)) ^ 2 * √(Real.exp (-γ j) * Real.exp (-γ k))) = 0 := by
    rw [Fin.sum_univ_two, he0, he1, Finset.sum_singleton, Finset.sum_singleton]
    have he01 : ({1} : Finset (Fin 2)).erase 1 = ∅ := by decide
    have he10 : ({0} : Finset (Fin 2)).erase 0 = ∅ := by decide
    rw [he01, he10, Finset.sum_empty, Finset.sum_empty, add_zero]
  have hpair :
      (∑ i : Fin 2, ∑ j ∈ (Finset.univ : Finset (Fin 2)).erase i,
          (1 - Real.exp (-γ i) * Real.exp (-γ j)) ^ 2) =
        2 * (1 - (Real.exp (-x)) ^ 2) ^ 2 := by
    rw [Fin.sum_univ_two, he0, he1, Finset.sum_singleton, Finset.sum_singleton, h0, h1]
    ring
  rw [htriple, hpair, mul_zero, add_zero]

private lemma twoAgent_ne_univ_values (γ : Fin 2 → ℝ) {S : Finset (Fin 2)}
    (hS : S ≠ Finset.univ) :
    varianceGainClosedForm γ S = 0 ∧
      0 ≤ expectedGainClosedForm γ S ∧ expectedGainClosedForm γ S ≤ 1 := by
  have hlt : S.card < 2 := by
    have hss : S ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr hS
    simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_lt_card hss
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hlt) with hcard0 | hcard1
  · rw [Finset.card_eq_zero.mp hcard0, varianceGainClosedForm_empty,
      expectedGainClosedForm_empty]
    norm_num
  · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcard1
    rw [hi, varianceGainClosedForm_singleton, expectedGainClosedForm_singleton]
    norm_num

private lemma exp_neg_one_lt_half : Real.exp (-1) < 1 / 2 := by
  have hexp : 2 < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  rw [Real.exp_neg]
  exact (inv_lt_iff_one_lt_mul₀ (Real.exp_pos 1)).mpr (by linarith)

/-- Two-agent example illustrating that finite termination (`k ∈ ℕ`) of Algorithm 3 (DoS) does not
admit a uniform iteration bound by the agent count $N$: for $N = 2$, $\gamma = (1, 1)$,
$\Gamma = 2 + 2e^{-1}$, $\lambda_0 = 1/100$, and $\alpha = 2$, `dsTerminationIndex` strictly
exceeds $N = 2$. -/
theorem exists_dsTerminationIndex_gt_card :
    let γ : Fin 2 → ℝ := ![1, 1]
    let Γ : ℝ := 2 + 2 * Real.exp (-1)
    let lam₀ : ℝ := 1 / 100
    let α : ℝ := 2
    0 < lam₀ ∧ 1 < α ∧ Γ ≤ expectedGainClosedForm γ Finset.univ ∧
      Fintype.card (Fin 2) < dsTerminationIndex γ Γ lam₀ α := by
  intro γ Γ lam₀ α
  have hEuniv : expectedGainClosedForm γ Finset.univ = 2 + 2 * Real.exp (-1) :=
    twoAgent_univ_expected 1 γ rfl rfl
  have hVuniv : varianceGainClosedForm γ Finset.univ = 2 * (1 - (Real.exp (-1)) ^ 2) ^ 2 :=
    twoAgent_univ_variance 1 γ rfl rfl
  refine ⟨by norm_num, by norm_num, hEuniv.ge, ?_⟩
  have hne : ∀ k : ℕ, k ≤ 6 → (dsIter γ lam₀ α k).1 ≠ Finset.univ := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [dsIter_zero]
      decide
    | succ k ih =>
      intro hk
      have hSk := ih (Nat.le_of_succ_le hk)
      obtain ⟨hVk, hEk0, _⟩ := twoAgent_ne_univ_values γ hSk
      have hle := sspOutput_le
        (fun T ↦ -((lam₀ * α ^ k) * expectedGainClosedForm γ T))
        (isSubmodular_neg_varianceGainClosedForm γ) (dsIter γ lam₀ α k).1
      have hSsucc : (dsIter γ lam₀ α (k + 1)).1 =
          sspOutput (fun T ↦ -((lam₀ * α ^ k) * expectedGainClosedForm γ T))
            (fun T ↦ -varianceGainClosedForm γ T) (dsIter γ lam₀ α k).1 := by
        rw [dsIter_succ, dsStep_def, dsIter_snd]
      rw [← hSsucc] at hle
      have hpow_le : α ^ k ≤ 32 := by
        have hk5 : k ≤ 5 := by omega
        calc
          α ^ k ≤ α ^ 5 := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ α) hk5
          _ = 32 := by norm_num [α]
      have hlam_pos : 0 ≤ lam₀ * α ^ k := by positivity
      have hlam_le : lam₀ * α ^ k ≤ 32 / 100 := by
        dsimp only [lam₀]
        linarith
      intro hU
      rw [hU, hEuniv, hVuniv, hVk] at hle
      have hexp_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
      have hexp_lt := exp_neg_one_lt_half
      have hsq_lt : (Real.exp (-1)) ^ 2 < 1 / 4 := by nlinarith
      have hV_gt : (9 : ℝ) / 8 < 2 * (1 - (Real.exp (-1)) ^ 2) ^ 2 := by
        have h1 : (3 : ℝ) / 4 < 1 - (Real.exp (-1)) ^ 2 := by linarith
        have h2 : (9 : ℝ) / 16 < (1 - (Real.exp (-1)) ^ 2) ^ 2 := by nlinarith
        linarith
      have hE_lt : lam₀ * α ^ k * (2 + 2 * Real.exp (-1)) < 96 / 100 := by
        have h1 : 2 + 2 * Real.exp (-1) < 3 := by linarith
        nlinarith
      have hEk_nonneg :
          0 ≤ lam₀ * α ^ k * expectedGainClosedForm γ (dsIter γ lam₀ α k).1 :=
        mul_nonneg hlam_pos hEk0
      set A := lam₀ * α ^ k * (2 + 2 * Real.exp (-1))
      set B := 2 * (1 - (Real.exp (-1)) ^ 2) ^ 2
      set C := lam₀ * α ^ k * expectedGainClosedForm γ (dsIter γ lam₀ α k).1
      linarith
  have hlt_gam : ∀ k ≤ 6, expectedGainClosedForm γ (dsIter γ lam₀ α k).1 < Γ := fun k hk ↦ by
    obtain ⟨_, _, hEk1⟩ := twoAgent_ne_univ_values γ (hne k hk)
    have hexp_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
    dsimp only [Γ]
    linarith
  classical
  have hex := exists_dsIter_feasible γ (by norm_num : 0 < lam₀) (by norm_num : 1 < α) hEuniv.ge
  rw [dsTerminationIndex, dite_eq_left hex]
  have hspec := Nat.find_spec hex
  have hgt6 : 6 < Nat.find hex := by
    by_contra hle6
    exact (hlt_gam (Nat.find hex) (not_lt.mp hle6)).not_ge hspec
  rw [Fintype.card_fin]
  omega

/-- Two-agent counterexample demonstrating the off-by-one multiplier indexing in Equation (14)
(`main_results_conf.tex:177-180`): for $N = 2$, $\gamma = (1, 1)$, $\Gamma = 1$,
$\lambda_0 = 1/100$, and $\alpha = 100$, Algorithm 3 terminates at `dsTerminationIndex = 1` with
a singleton set, which fails `IsSSPLocalMin` at the post-increment multiplier
$\lambda_0 \alpha^1 = 1$. -/
theorem exists_dsSelect_not_isSSPLocalMin_post :
    let γ : Fin 2 → ℝ := ![1, 1]
    let Γ : ℝ := 1
    let lam₀ : ℝ := 1 / 100
    let α : ℝ := 100
    let k_star := dsTerminationIndex γ Γ lam₀ α
    k_star = 1 ∧
      ¬ IsSSPLocalMin
          (fun S ↦ -(lam₀ * α ^ k_star * expectedGainClosedForm γ S))
          (fun S ↦ -varianceGainClosedForm γ S) (dsSelect γ Γ lam₀ α) := by
  intro γ Γ lam₀ α k_star
  have hEuniv : expectedGainClosedForm γ Finset.univ = 2 + 2 * Real.exp (-1) :=
    twoAgent_univ_expected 1 γ rfl rfl
  have hVuniv : varianceGainClosedForm γ Finset.univ = 2 * (1 - (Real.exp (-1)) ^ 2) ^ 2 :=
    twoAgent_univ_variance 1 γ rfl rfl
  let S₁ := (dsIter γ lam₀ α 1).1
  have hS₁_def : S₁ = sspOutput (fun T ↦ -(lam₀ * expectedGainClosedForm γ T))
      (fun T ↦ -varianceGainClosedForm γ T) ∅ := by
    change (dsIter γ lam₀ α 1).1 = _
    rw [dsIter_succ, dsStep_def, dsIter_zero]
  have hS₁_ne_univ : S₁ ≠ Finset.univ := by
    have hle := sspOutput_le (fun T ↦ -(lam₀ * expectedGainClosedForm γ T))
      (isSubmodular_neg_varianceGainClosedForm γ) (∅ : Finset (Fin 2))
    rw [← hS₁_def, expectedGainClosedForm_empty, varianceGainClosedForm_empty] at hle
    intro hU
    rw [hU, hEuniv, hVuniv] at hle
    have hexp_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
    have hexp_lt := exp_neg_one_lt_half
    have hsq_lt : (Real.exp (-1)) ^ 2 < 1 / 4 := by nlinarith
    have hV_gt : (9 : ℝ) / 8 < 2 * (1 - (Real.exp (-1)) ^ 2) ^ 2 := by
      have h1 : (3 : ℝ) / 4 < 1 - (Real.exp (-1)) ^ 2 := by linarith
      have h2 : (9 : ℝ) / 16 < (1 - (Real.exp (-1)) ^ 2) ^ 2 := by nlinarith
      linarith
    dsimp only [lam₀] at hle
    linarith
  have hS₁_ne_empty : S₁ ≠ ∅ := by
    have hloc : IsSSPLocalMin (fun T ↦ -(lam₀ * expectedGainClosedForm γ T))
        (fun T ↦ -varianceGainClosedForm γ T) S₁ := by
      rw [hS₁_def]
      exact isSSPLocalMin_sspOutput _ (isSubmodular_neg_varianceGainClosedForm γ) ∅
    intro hE
    rw [hE] at hloc
    let e₀ : Fin 2 := sspPerm (∅ : Finset (Fin 2)) 0
    have hT := (isSSPLocalMin_iff.mp hloc) {e₀}
    have hmod_empty : sspModularApprox (fun T ↦ -varianceGainClosedForm γ T) ∅ ∅ = 0 := by
      rw [sspModularApprox_eq, varianceGainClosedForm_empty, neg_zero]
    have hmod_e₀ : sspModularApprox (fun T ↦ -varianceGainClosedForm γ T) ∅ {e₀} = 0 := by
      rw [sspModularApprox_def, varianceGainClosedForm_empty, neg_zero, zero_add,
        Finset.sum_singleton, greedyVec_sub_const, greedyVec_apply]
      have hsymm : (sspPerm (∅ : Finset (Fin 2))).symm e₀ = 0 := Equiv.symm_apply_apply _ _
      rw [hsymm, Fin.castSucc_zero, chainPrefix_zero, marginalReturn_def, Finset.insert_empty,
        varianceGainClosedForm_singleton, varianceGainClosedForm_empty]
      ring
    rw [hmod_empty, hmod_e₀] at hT
    rw [expectedGainClosedForm_empty, expectedGainClosedForm_singleton] at hT
    dsimp only [lam₀] at hT
    linarith
  have hS₁_card : S₁.card = 1 := by
    have hlt : S₁.card < 2 := by
      have hss : S₁ ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr hS₁_ne_univ
      simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_lt_card hss
    have hpos : 0 < S₁.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS₁_ne_empty)
    omega
  obtain ⟨i₁, hi₁⟩ := Finset.card_eq_one.mp hS₁_card
  have hk1 : k_star = 1 := by
    classical
    have hex : ∃ k : ℕ, Γ ≤ expectedGainClosedForm γ (dsIter γ lam₀ α k).1 :=
      exists_dsIter_feasible γ (by norm_num : 0 < lam₀) (by norm_num : 1 < α)
        (by rw [hEuniv]; have := Real.exp_pos (-1); dsimp only [Γ]; linarith)
    change (if h : ∃ k : ℕ, Γ ≤ expectedGainClosedForm γ (dsIter γ lam₀ α k).1
      then Nat.find h else 0) = 1
    rw [dite_eq_left hex, Nat.find_eq_iff]
    refine ⟨?_, fun m hm ↦ ?_⟩
    · change Γ ≤ expectedGainClosedForm γ S₁
      rw [hi₁, expectedGainClosedForm_singleton]
    · obtain rfl : m = 0 := Nat.lt_one_iff.mp hm
      rw [dsIter_zero, expectedGainClosedForm_empty]
      dsimp only [Γ]
      norm_num
  refine ⟨hk1, ?_⟩
  have hk1' : dsTerminationIndex γ Γ lam₀ α = 1 := hk1
  rw [hk1, dsSelect_def, hk1']
  change ¬ IsSSPLocalMin (fun S ↦ -(lam₀ * α ^ 1 * expectedGainClosedForm γ S))
    (fun S ↦ -varianceGainClosedForm γ S) S₁
  intro hloc
  have huniv := (isSSPLocalMin_iff.mp hloc) Finset.univ
  have hmod1 := sspModularApprox_eq (fun T ↦ -varianceGainClosedForm γ T) S₁
  have hmodU := sspModularApprox_univ (fun T ↦ -varianceGainClosedForm γ T) S₁
  rw [hmod1, hmodU, hi₁] at huniv
  rw [expectedGainClosedForm_singleton, varianceGainClosedForm_singleton,
    hEuniv, hVuniv] at huniv
  have hlam1 : lam₀ * α ^ 1 = 1 := by norm_num [lam₀, α]
  rw [hlam1] at huniv
  have hexp1_lt : Real.exp 1 < 272 / 100 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hexp1_gt : 271 / 100 < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hexp_gt : 100 / 272 < Real.exp (-1) := by
    rw [Real.exp_neg, lt_inv_comm₀ (by norm_num) (Real.exp_pos 1)]
    simpa using hexp1_lt
  have hexp_lt : Real.exp (-1) < 100 / 271 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
    simpa using hexp1_gt
  have hsq : (1 - (Real.exp (-1)) ^ 2) ^ 2 < 75 / 100 := by
    have hlo : (135 / 1000 : ℝ) < (Real.exp (-1)) ^ 2 := by nlinarith
    have hhi : (Real.exp (-1)) ^ 2 < 1 := by nlinarith
    nlinarith
  nlinarith

/-- **Suboptimality ratio of the DoS algorithm (`simulations_conf.tex:13-17`)**: for any feasible
instance with positive optimal gain variance, `suboptimalityRatio γ (dsSelect γ Γ lam₀ α) S_star`
is at least $1$. -/
theorem suboptimalityRatio_dsSelect_ge_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {γ : ι → ℝ} {Γ lam₀ α : ℝ} {S_star : Finset ι}
    (hlam : 0 < lam₀) (hα : 1 < α)
    (hfeas : Γ ≤ expectedGainClosedForm γ Finset.univ)
    (hopt : IsOptimalGainSelection γ Γ S_star)
    (hvar : 0 < varianceGainClosedForm γ S_star) :
    1 ≤ suboptimalityRatio γ (dsSelect γ Γ lam₀ α) S_star := by
  rw [suboptimalityRatio_apply]
  have hds : Γ ≤ expectedGainClosedForm γ (dsSelect γ Γ lam₀ α) :=
    expectedGainClosedForm_dsSelect_ge γ hlam hα hfeas
  exact (one_le_div hvar).mpr ((isOptimalGainSelection_iff.mp hopt).2 _ hds)

end DSAlgorithm

end Papers.arxiv_2003_12637
