module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ni Ding, Mohammad Amin Zarrabian, Parastoo
   Sadeghi, "$\alpha$-leakage by R\'{e}nyi Divergence and Sibson Mutual Information",
   arXiv:2405.00423 (v1), https://arxiv.org/abs/2405.00423. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import PaperLib.InformationTheory.RenyiCapacity.Basic
public import PaperLib.InformationTheory.RenyiCapacity.Endpoints
public import Papers.arxiv_2405_00423.FTildeInfoGain
public import TauCeti.Probability.Kernel.PMF

import Mathlib.Probability.ProbabilityMassFunction.Monad

/-!
# $\alpha$-Leakage: Maximum Information Gain and Sibson Mutual Information

This module formalizes Section IV ($\alpha$-Leakage: Maximum Information Gain) of Ni Ding, Mohammad
Amin Zarrabian, and Parastoo Sadeghi, *$\alpha$-leakage by Rényi Divergence and Sibson Mutual
Information* (`arXiv:2405.00423v1`), directly on the canonical shared carriers
`InformationTheory.DiscreteChannel`, `InformationTheory.channelJointPMF`,
`InformationTheory.channelOutputPMF`, and `InformationTheory.channelSibsonMutualInfo`:
1. Bayes posterior `posteriorPMF` and its exact factorization against
   `InformationTheory.channelOutputPMF`.
2. Posterior $\tilde{f}$-mean decompositions of `InformationTheory.channelSibsonMutualInfo` across
   all extended orders $\alpha \in [0, \infty]$ (Section IV, line 341 and boundary limits at
   $\alpha \in \{0, 1, \infty\}$).
3. Joint $\tilde{f}$-mean information gain (`jointFTildeInfoGain` in `ℝ` and unrestricted
   `jointFTildeInfoGainEReal` in `EReal`), optimal soft decision `optimalSoftDecision`, and
   Theorem 1 (`\label{theo:Leak}`: `\label{eq:GainDiv}`, and `\label{eq:MaxErrExp}`) across all
   $\alpha \in [0, \infty]$.

## Main declarations

* `Papers.arxiv_2405_00423.posteriorPMF`,
  `Papers.arxiv_2405_00423.channelOutputPMF_mul_posteriorPMF_toReal`,
  `Papers.arxiv_2405_00423.posteriorPMF_support_subset`: Bayes posterior $\mathbf{P}_{X|Y=y}$.
* `Papers.arxiv_2405_00423.channelSibsonMutualInfo_ofReal_eq_fTildeMean_posterior`,
  `Papers.arxiv_2405_00423.channelSibsonMutualInfo_zero_eq_inf_posterior`,
  `Papers.arxiv_2405_00423.channelSibsonMutualInfo_one_eq_sum_posterior`,
  `Papers.arxiv_2405_00423.channelSibsonMutualInfo_top_eq_log_sum_posterior`: posterior
  representations of `InformationTheory.channelSibsonMutualInfo` across $\alpha \in [0, \infty]$.
* `Papers.arxiv_2405_00423.jointFTildeInfoGain`,
  `Papers.arxiv_2405_00423.jointFTildeInfoGainEReal`,
  `Papers.arxiv_2405_00423.jointFTildeInfoGain_zero_eq_log_inf_joint`,
  `Papers.arxiv_2405_00423.jointFTildeInfoGain_one_eq_sum_joint`,
  `Papers.arxiv_2405_00423.jointFTildeInfoGain_ofReal_eq_sum_univ`,
  `Papers.arxiv_2405_00423.jointFTildeInfoGain_ofReal_eq_fTildeMean`,
  `Papers.arxiv_2405_00423.jointFTildeInfoGain_ofReal_eq_fTildeMean_joint`,
  `Papers.arxiv_2405_00423.optimalSoftDecision`,
  `Papers.arxiv_2405_00423.optimalSoftDecision_ofReal_toReal_of_ne_zero`: joint
  $\tilde{f}$-mean information gain and optimal soft decision $P_{\hat{X}|Y}^*$.
* `Papers.arxiv_2405_00423.isGreatest_elementaryAlphaLeakage`,
  `Papers.arxiv_2405_00423.csSup_elementaryAlphaLeakage_eq_pmfRenyiDiv`,
  `Papers.arxiv_2405_00423.isGreatest_elementaryAlphaLeakage_top`,
  `Papers.arxiv_2405_00423.isGreatest_elementaryAlphaLeakageEReal`,
  `Papers.arxiv_2405_00423.isGreatest_jointFTildeInfoGain`,
  `Papers.arxiv_2405_00423.csSup_jointFTildeInfoGain_eq_channelSibsonMutualInfo`,
  `Papers.arxiv_2405_00423.isGreatest_jointFTildeInfoGain_top`,
  `Papers.arxiv_2405_00423.isGreatest_jointFTildeInfoGainEReal`,
  `Papers.arxiv_2405_00423.iSup_jointFTildeInfoGainEReal_eq_channelSibsonMutualInfo`: Theorem 1.

## Source correspondence

* `\label{theo:Leak}`, `\label{eq:MaxErrExp}` in
  `ITW2024.tex` (lines 317–355):
  `channelSibsonMutualInfo_ofReal_eq_fTildeMean_posterior`, `jointFTildeInfoGain`,
  `jointFTildeInfoGainEReal`, `jointFTildeInfoGain_zero_eq_log_inf_joint`,
  `jointFTildeInfoGain_one_eq_sum_joint`, `jointFTildeInfoGain_ofReal_eq_fTildeMean`,
  `jointFTildeInfoGain_ofReal_eq_fTildeMean_joint`, `jointFTildeInfoGain_ofReal_eq_sum_univ`,
  `optimalSoftDecision`, `optimalSoftDecision_ofReal_toReal`,
  `optimalSoftDecision_ofReal_toReal_of_ne_zero`,
  `fTildeInfoGain_optimalSoftDecision_eq_pmfRenyiDiv`,
  `isGreatest_elementaryAlphaLeakage`, `csSup_elementaryAlphaLeakage_eq_pmfRenyiDiv`,
  `isGreatest_elementaryAlphaLeakageEReal`, `jointFTildeInfoGain_optimalSoftDecision`,
  `jointFTildeInfoGain_le_channelSibsonMutualInfo`, `isGreatest_jointFTildeInfoGain`,
  `csSup_jointFTildeInfoGain_eq_channelSibsonMutualInfo`, `isGreatest_jointFTildeInfoGainEReal`,
  `iSup_jointFTildeInfoGainEReal_eq_channelSibsonMutualInfo`.

## Formalization notes

None in Section IV (beyond the $\alpha = 0$ maximizer formula convention noted in
`Papers/arxiv_2405_00423/README.md` under `## Formalization Notes` and `## Refuted Key Results`).
-/

public section

noncomputable section

open InformationTheory MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2405_00423

/-! ### Bayes Posterior Distribution for a Discrete Channel -/

section PosteriorDistribution

variable {X Y : Type*}

theorem channelOutputPMF_eq_zero_iff {P_X : PMF X} {W : DiscreteChannel X Y} {y : Y} :
    channelOutputPMF P_X W y = 0 ↔ ∀ x : X, W x y * P_X x = 0 := by
  rw [channelOutputPMF_def, PMF.bind_apply, tsum_eq_zero_iff]
  exact forall_congr' fun x ↦ by rw [mul_comm]

theorem mem_suppFinset_channelJointPMF_iff [Fintype X] [Fintype Y] {P_X : PMF X}
    {W : DiscreteChannel X Y} {xy : X × Y} :
    xy ∈ suppFinset (channelJointPMF P_X W) ↔ P_X xy.1 ≠ 0 ∧ W xy.1 xy.2 ≠ 0 := by
  rw [mem_suppFinset_iff, channelJointPMF_apply_prod, mul_ne_zero_iff]

/-- The posterior distribution $\mathbf{P}_{X|Y=y} \in \triangle_X$ given channel output $y \in Y$,
defined by Bayes' rule $P_{X|Y=y}(x) = \frac{P_{Y|X}(y|x) P_X(x)}{P_Y(y)}$ whenever $P_Y(y) > 0$,
and defaulting to the prior $\mathbf{P}_X$ when $P_Y(y) = 0$. -/
def posteriorPMF [Fintype X] (P_X : PMF X) (W : DiscreteChannel X Y) (y : Y) : PMF X :=
  if hy : channelOutputPMF P_X W y ≠ 0 then
    mkNormalizedPMF (fun x ↦ (W x y).toReal * (P_X x).toReal)
      (fun _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      (by
        have hsum : 0 < ∑ x : X, (W x y).toReal * (P_X x).toReal := by
          have heq : (∑ x : X, (W x y).toReal * (P_X x).toReal) =
              (channelOutputPMF P_X W y).toReal := by
            rw [toReal_channelOutputPMF_apply]
            exact Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
          rw [heq]
          exact ENNReal.toReal_pos hy ((channelOutputPMF P_X W).apply_ne_top y)
        by_contra! hle
        exact hsum.ne' (Finset.sum_eq_zero fun x _ ↦ le_antisymm (hle x)
          (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)))
  else P_X

/-- Definitional unfolding of `posteriorPMF`. -/
theorem posteriorPMF_def [Fintype X] (P_X : PMF X) (W : DiscreteChannel X Y) (y : Y) :
    posteriorPMF P_X W y =
      if hy : channelOutputPMF P_X W y ≠ 0 then
        mkNormalizedPMF (fun x ↦ (W x y).toReal * (P_X x).toReal)
          (fun _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
          (by
            have hsum : 0 < ∑ x : X, (W x y).toReal * (P_X x).toReal := by
              have heq : (∑ x : X, (W x y).toReal * (P_X x).toReal) =
                  (channelOutputPMF P_X W y).toReal := by
                rw [toReal_channelOutputPMF_apply]
                exact Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
              rw [heq]
              exact ENNReal.toReal_pos hy ((channelOutputPMF P_X W).apply_ne_top y)
            by_contra! hle
            exact hsum.ne' (Finset.sum_eq_zero fun x _ ↦ le_antisymm (hle x)
              (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)))
      else P_X := (rfl)

/-- Bayes' rule formula for `(posteriorPMF P_X W y x).toReal` when `channelOutputPMF P_X W y ≠ 0`.
-/
theorem posteriorPMF_toReal_of_ne_zero [Fintype X] {P_X : PMF X} {W : DiscreteChannel X Y} {y : Y}
    (hy : channelOutputPMF P_X W y ≠ 0) (x : X) :
    (posteriorPMF P_X W y x).toReal =
      (W x y).toReal * (P_X x).toReal / (channelOutputPMF P_X W y).toReal := by
  rw [posteriorPMF_def, dite_eq_left_of_eq_true (eq_true hy), mkNormalizedPMF_toReal,
    toReal_channelOutputPMF_apply]
  congr 1
  exact Finset.sum_congr rfl fun x' _ ↦ mul_comm _ _

/-- When `channelOutputPMF P_X W y = 0`, `posteriorPMF P_X W y = P_X`. -/
theorem posteriorPMF_of_eq_zero [Fintype X] {P_X : PMF X} {W : DiscreteChannel X Y} {y : Y}
    (hy : channelOutputPMF P_X W y = 0) :
    posteriorPMF P_X W y = P_X := by
  rw [posteriorPMF_def, dite_eq_right_of_eq_false (eq_false (not_not.2 hy))]

/-- Exact Bayes factorization $P_Y(y) P_{X|Y=y}(x) = P_{Y|X}(y|x) P_X(x)$ for all $(x, y)$. -/
theorem channelOutputPMF_mul_posteriorPMF_toReal [Fintype X] (P_X : PMF X)
    (W : DiscreteChannel X Y) (x : X) (y : Y) :
    (channelOutputPMF P_X W y).toReal * (posteriorPMF P_X W y x).toReal =
      (W x y).toReal * (P_X x).toReal := by
  by_cases hy : channelOutputPMF P_X W y ≠ 0
  · have hy_pos : 0 < (channelOutputPMF P_X W y).toReal :=
      ENNReal.toReal_pos hy ((channelOutputPMF P_X W).apply_ne_top y)
    rw [posteriorPMF_toReal_of_ne_zero hy, mul_div_cancel₀ _ hy_pos.ne']
  · push Not at hy
    have hxy0 : W x y * P_X x = 0 := (channelOutputPMF_eq_zero_iff.1 hy) x
    have hxy_real : (W x y).toReal * (P_X x).toReal = 0 := by
      rw [← ENNReal.toReal_mul, hxy0, ENNReal.toReal_zero]
    simp [hy, hxy_real]

/-- The support of the posterior $\mathbf{P}_{X|Y=y}$ is always contained in the support of the
prior $\mathbf{P}_X$. -/
theorem posteriorPMF_support_subset [Fintype X] (P_X : PMF X) (W : DiscreteChannel X Y) (y : Y) :
    (posteriorPMF P_X W y).support ⊆ P_X.support := by
  by_cases hy : channelOutputPMF P_X W y ≠ 0
  · intro x hx
    rw [posteriorPMF_def, dite_eq_left_of_eq_true (eq_true hy),
      mem_support_mkNormalizedPMF_iff] at hx
    rw [PMF.mem_support_iff]
    intro hPx0
    simp [hPx0] at hx
  · push Not at hy
    rw [posteriorPMF_of_eq_zero hy]

theorem mem_suppFinset_posteriorPMF_iff [Fintype X] {P_X : PMF X} {W : DiscreteChannel X Y}
    {y : Y} (hy : channelOutputPMF P_X W y ≠ 0) {x : X} :
    x ∈ suppFinset (posteriorPMF P_X W y) ↔ W x y ≠ 0 ∧ P_X x ≠ 0 := by
  rw [posteriorPMF_def, dite_eq_left_of_eq_true (eq_true hy), mem_suppFinset_mkNormalizedPMF_iff]
  refine ⟨fun h ↦ ⟨fun h1 ↦ by simp [h1] at h, fun h2 ↦ by simp [h2] at h⟩,
    fun ⟨h1, h2⟩ ↦ mul_pos (ENNReal.toReal_pos h1 ((W x).apply_ne_top y))
      (ENNReal.toReal_pos h2 (P_X.apply_ne_top x))⟩

end PosteriorDistribution

/-! ### Section IV: Posterior Representations of `InformationTheory.channelSibsonMutualInfo` -/

section SibsonPosteriorDecompositions

variable {X Y : Type*}

/-- For every $y \in \mathrm{supp}(P_Y)$ and $\alpha > 0$,
$\sum_{x \in \mathrm{supp}(P_{X|Y=y})} P_{X|Y=y}(x)^\alpha P_X(x)^{1 - \alpha} =
  P_Y(y)^{-\alpha} \sum_{x \in X} P_X(x) P_{Y|X}(y|x)^\alpha$. -/
theorem sum_posterior_rpow_eq [Fintype X] [Fintype Y] {α : ℝ} (hα₀ : 0 < α) (P_X : PMF X)
    (W : DiscreteChannel X Y) {y : Y} (hy : y ∈ suppFinset (channelOutputPMF P_X W)) :
    (∑ x ∈ suppFinset (posteriorPMF P_X W y),
      (posteriorPMF P_X W y x).toReal ^ α * (P_X x).toReal ^ (1 - α)) =
      (channelOutputPMF P_X W y).toReal ^ (-α) *
        ∑ x : X, (P_X x).toReal * (W x y).toReal ^ α := by
  have hy_ne : channelOutputPMF P_X W y ≠ 0 := mem_suppFinset_iff.1 hy
  have hy_pos : 0 < (channelOutputPMF P_X W y).toReal := toReal_pos_of_mem_suppFinset hy
  rw [Finset.mul_sum,
    ← Finset.sum_subset (Finset.subset_univ (suppFinset (posteriorPMF P_X W y)))]
  · refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hPx_pos : 0 < (P_X x).toReal :=
      toReal_pos_of_support_subset (posteriorPMF_support_subset P_X W y) hx
    rw [posteriorPMF_toReal_of_ne_zero hy_ne x,
      Real.div_rpow (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) hy_pos.le,
      Real.mul_rpow ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
      div_eq_mul_inv, ← Real.rpow_neg hy_pos.le]
    calc
      ((W x y).toReal ^ α * (P_X x).toReal ^ α) *
          (channelOutputPMF P_X W y).toReal ^ (-α) * (P_X x).toReal ^ (1 - α)
        = (channelOutputPMF P_X W y).toReal ^ (-α) *
            (((P_X x).toReal ^ α * (P_X x).toReal ^ (1 - α)) * (W x y).toReal ^ α) := by ring
      _ = (channelOutputPMF P_X W y).toReal ^ (-α) *
            ((P_X x).toReal * (W x y).toReal ^ α) := by
          rw [← Real.rpow_add hPx_pos, add_sub_cancel, Real.rpow_one]
  · intro x _ hx
    rw [mem_suppFinset_posteriorPMF_iff hy_ne, not_and_or, not_ne_iff, not_ne_iff] at hx
    rcases hx with hxy0 | hx0
    · simp [hxy0, Real.zero_rpow hα₀.ne']
    · simp [hx0]

/-- **Equation on line 341 in Proof of Theorem 1**: for all finite orders
$\alpha \in (0, 1) \cup (1, \infty)$, `InformationTheory.channelSibsonMutualInfo` is the
$\tilde{f}$-mean under $\mathbf{P}_Y$ of $D_\alpha(\mathbf{P}_{X|Y=y} \Vert \mathbf{P}_X)$. -/
theorem channelSibsonMutualInfo_ofReal_eq_fTildeMean_posterior [Fintype X] [Fintype Y]
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≠ 1) (P_X : PMF X) (W : DiscreteChannel X Y) :
    channelSibsonMutualInfo (ENNReal.ofReal α) P_X W =
      (α / (α - 1)) * Real.log (∑ y ∈ suppFinset (channelOutputPMF P_X W),
        (channelOutputPMF P_X W y).toReal *
          Real.exp (((α - 1) / α) *
            pmfRenyiDiv (ENNReal.ofReal α) (posteriorPMF P_X W y) P_X)) := by
  rw [channelSibsonMutualInfo_ofReal_eq hα₀ hα₁, sibsonPartitionSum_def]
  congr 2
  rw [← Finset.sum_subset (Finset.subset_univ (suppFinset (channelOutputPMF P_X W)))]
  · refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hy_pos : 0 < (channelOutputPMF P_X W y).toReal := toReal_pos_of_mem_suppFinset hy
    have hZ_pos : 0 < ∑ x ∈ suppFinset (posteriorPMF P_X W y),
        (posteriorPMF P_X W y x).toReal ^ α * (P_X x).toReal ^ (1 - α) :=
      sum_tilted_weight_pos (posteriorPMF P_X W y) P_X (posteriorPMF_support_subset P_X W y) α
    have hsum_nn : 0 ≤ ∑ x : X, (P_X x).toReal * (W x y).toReal ^ α :=
      Finset.sum_nonneg fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg
        (Real.rpow_nonneg ENNReal.toReal_nonneg _)
    rw [pmfRenyiDiv_ofReal_eq_log_sum_rpow hα₀ hα₁ (posteriorPMF P_X W y) P_X
      (posteriorPMF_support_subset P_X W y)]
    have hexp : ((α - 1) / α) * ((α - 1)⁻¹ * Real.log
        (∑ x ∈ suppFinset (posteriorPMF P_X W y),
          (posteriorPMF P_X W y x).toReal ^ α * (P_X x).toReal ^ (1 - α))) =
        Real.log ((∑ x ∈ suppFinset (posteriorPMF P_X W y),
          (posteriorPMF P_X W y x).toReal ^ α * (P_X x).toReal ^ (1 - α)) ^ α⁻¹) := by
      rw [Real.log_rpow hZ_pos]
      field_simp [hα₀.ne', sub_ne_zero.2 hα₁]
    rw [hexp, Real.exp_log (Real.rpow_pos_of_pos hZ_pos α⁻¹),
      sum_posterior_rpow_eq hα₀ P_X W hy,
      Real.mul_rpow (Real.rpow_nonneg hy_pos.le _) hsum_nn,
      ← Real.rpow_mul hy_pos.le, neg_mul, mul_inv_cancel₀ hα₀.ne', Real.rpow_neg_one,
      ← mul_assoc, mul_inv_cancel₀ hy_pos.ne', one_mul]
  · intro y _ hy
    rw [mem_suppFinset_iff, Classical.not_not, channelOutputPMF_eq_zero_iff] at hy
    have hsum0 : (∑ x : X, (P_X x).toReal * (W x y).toReal ^ α) = 0 := by
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      rcases mul_eq_zero.1 (hy x) with hxy0 | hx0
      · simp [hxy0, Real.zero_rpow hα₀.ne']
      · simp [hx0]
    rw [hsum0, Real.zero_rpow (inv_ne_zero hα₀.ne')]

/-- At $\alpha = 0$, `channelSibsonMutualInfo 0 P_X W` equals
$\min_{y \in \mathrm{supp}(P_Y)} D_0(\mathbf{P}_{X|Y=y} \Vert \mathbf{P}_X)$. -/
theorem channelSibsonMutualInfo_zero_eq_inf_posterior [Fintype X] [Fintype Y]
    (P_X : PMF X) (W : DiscreteChannel X Y) :
    channelSibsonMutualInfo 0 P_X W =
      (suppFinset (channelOutputPMF P_X W)).inf'
        (suppFinset_nonempty (channelOutputPMF P_X W))
        fun y ↦ pmfRenyiDiv 0 (posteriorPMF P_X W y) P_X := by
  have : Nonempty Y := ⟨(suppFinset_nonempty (channelOutputPMF P_X W)).choose⟩
  rw [channelSibsonMutualInfo_zero_eq_sup']
  have hwt_eq : ∀ y ∈ suppFinset (channelOutputPMF P_X W),
      channelZeroWeight P_X W y = ∑ x ∈ suppFinset (posteriorPMF P_X W y), (P_X x).toReal := by
    intro y hy
    have hy_ne : channelOutputPMF P_X W y ≠ 0 := mem_suppFinset_iff.1 hy
    rw [channelZeroWeight_def]
    classical
    symm
    refine Finset.sum_subset_zero_on_sdiff ?_ ?_ fun _ _ ↦ rfl
    · intro x hx
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ x, pos_iff_ne_zero.2 (mem_suppFinset_posteriorPMF_iff hy_ne |>.1 hx).1⟩
    · intro x hx
      rw [Finset.mem_sdiff, Finset.mem_filter, mem_suppFinset_posteriorPMF_iff hy_ne] at hx
      have hPx0 : P_X x = 0 := by
        by_contra hPx
        exact hx.2 ⟨pos_iff_ne_zero.1 hx.1.2, hPx⟩
      simp [hPx0]
  have hwt_zero : ∀ y : Y, y ∉ suppFinset (channelOutputPMF P_X W) →
      channelZeroWeight P_X W y = 0 := by
    intro y hy
    rw [mem_suppFinset_iff, Classical.not_not, channelOutputPMF_eq_zero_iff] at hy
    rw [channelZeroWeight_def]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [Finset.mem_filter] at hx
    have hPx0 : P_X x = 0 := (mul_eq_zero.1 (hy x)).resolve_left (pos_iff_ne_zero.1 hx.2)
    simp [hPx0]
  set S : Finset Y := suppFinset (channelOutputPMF P_X W)
  have hS_ne : S.Nonempty := suppFinset_nonempty (channelOutputPMF P_X W)
  have hsup_eq : Finset.univ.sup' Finset.univ_nonempty (channelZeroWeight P_X W) =
      S.sup' hS_ne (fun y ↦ ∑ x ∈ suppFinset (posteriorPMF P_X W y), (P_X x).toReal) := by
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun y _ ↦ ?_
      by_cases hy : y ∈ S
      · rw [hwt_eq y hy]
        exact Finset.le_sup' (fun y' ↦ ∑ x ∈ suppFinset (posteriorPMF P_X W y'), (P_X x).toReal) hy
      · rw [hwt_zero y hy]
        obtain ⟨y₀, hy₀⟩ := hS_ne
        exact (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg).trans
          (Finset.le_sup' (fun y' ↦ ∑ x ∈ suppFinset (posteriorPMF P_X W y'), (P_X x).toReal) hy₀)
    · refine Finset.sup'_le _ _ fun y hy ↦ ?_
      rw [← hwt_eq y hy]
      exact Finset.le_sup' (channelZeroWeight P_X W) (Finset.mem_univ y)
  rw [hsup_eq]
  obtain ⟨y₁, hy₁, hmax⟩ := Finset.exists_mem_eq_sup' hS_ne
    (fun y ↦ ∑ x ∈ suppFinset (posteriorPMF P_X W y), (P_X x).toReal)
  have hpos : ∀ y ∈ S, 0 < ∑ x ∈ suppFinset (posteriorPMF P_X W y), (P_X x).toReal := fun y _ ↦ by
    obtain ⟨x₀, hx₀⟩ := suppFinset_nonempty (posteriorPMF P_X W y)
    exact (toReal_pos_of_support_subset (posteriorPMF_support_subset P_X W y) hx₀).trans_le
      (Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg) hx₀)
  refine le_antisymm ?_ ?_
  · refine Finset.le_inf' _ _ fun y hy ↦ ?_
    rw [pmfRenyiDiv_zero, neg_le_neg_iff]
    exact Real.log_le_log (hpos y hy)
      (Finset.le_sup' (fun y' ↦ ∑ x ∈ suppFinset (posteriorPMF P_X W y'), (P_X x).toReal) hy)
  · exact (Finset.inf'_le (fun y ↦ pmfRenyiDiv 0 (posteriorPMF P_X W y) P_X) hy₁).trans_eq
      (by rw [pmfRenyiDiv_zero, ← hmax])

/-- At $\alpha = 1$, `channelSibsonMutualInfo 1 P_X W` equals the expected KL divergence
$\sum_{y \in \mathrm{supp}(P_Y)} P_Y(y) D_1(\mathbf{P}_{X|Y=y} \Vert \mathbf{P}_X)$. -/
theorem channelSibsonMutualInfo_one_eq_sum_posterior [Fintype X] [Fintype Y]
    (P_X : PMF X) (W : DiscreteChannel X Y) :
    channelSibsonMutualInfo 1 P_X W =
      ∑ y ∈ suppFinset (channelOutputPMF P_X W),
        (channelOutputPMF P_X W y).toReal * pmfRenyiDiv 1 (posteriorPMF P_X W y) P_X := by
  rw [channelSibsonMutualInfo_one_eq_channelMutualInfoNat, channelMutualInfoNat_def,
    Finset.sum_comm]
  symm
  rw [← Finset.sum_subset (Finset.subset_univ (suppFinset (channelOutputPMF P_X W)))]
  · refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hy_ne : channelOutputPMF P_X W y ≠ 0 := mem_suppFinset_iff.1 hy
    have hy_pos : 0 < (channelOutputPMF P_X W y).toReal := toReal_pos_of_mem_suppFinset hy
    rw [pmfRenyiDiv_one, Finset.mul_sum,
      ← Finset.sum_subset (Finset.subset_univ (suppFinset (posteriorPMF P_X W y)))]
    · refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hPx_pos : 0 < (P_X x).toReal :=
        toReal_pos_of_support_subset (posteriorPMF_support_subset P_X W y) hx
      rw [← mul_assoc, channelOutputPMF_mul_posteriorPMF_toReal, mul_comm (W x y).toReal,
        posteriorPMF_toReal_of_ne_zero hy_ne x]
      congr 2
      field_simp [hPx_pos.ne', hy_pos.ne']
    · intro x _ hx
      rw [mem_suppFinset_posteriorPMF_iff hy_ne, not_and_or, not_ne_iff, not_ne_iff] at hx
      rcases hx with hxy0 | hx0
      · simp [hxy0]
      · simp [hx0]
  · intro y _ hy
    rw [mem_suppFinset_iff, Classical.not_not, channelOutputPMF_eq_zero_iff] at hy
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    rcases mul_eq_zero.1 (hy x) with hxy0 | hx0
    · simp [hxy0]
    · simp [hx0]

/-- At $\alpha = \infty$, `channelSibsonMutualInfo ∞ P_X W` equals
$\log \sum_{y \in \mathrm{supp}(P_Y)} P_Y(y) \exp(D_\infty(\mathbf{P}_{X|Y=y} \Vert \mathbf{P}_X))$.
-/
theorem channelSibsonMutualInfo_top_eq_log_sum_posterior [Fintype X] [Fintype Y]
    (P_X : PMF X) (W : DiscreteChannel X Y) :
    channelSibsonMutualInfo ∞ P_X W =
      Real.log (∑ y ∈ suppFinset (channelOutputPMF P_X W),
        (channelOutputPMF P_X W y).toReal *
          Real.exp (pmfRenyiDiv ∞ (posteriorPMF P_X W y) P_X)) := by
  rw [show (∞ : ℝ≥0∞) = ⊤ from rfl, channelSibsonMutualInfo_top_eq_sup']
  congr 1
  rw [← Finset.sum_subset (Finset.subset_univ (suppFinset (channelOutputPMF P_X W)))]
  · refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hy_ne : channelOutputPMF P_X W y ≠ 0 := mem_suppFinset_iff.1 hy
    have hy_pos : 0 < (channelOutputPMF P_X W y).toReal := toReal_pos_of_mem_suppFinset hy
    set M_y : ℝ := (suppFinset (posteriorPMF P_X W y)).sup'
      (suppFinset_nonempty (posteriorPMF P_X W y))
      fun x ↦ (posteriorPMF P_X W y x).toReal / (P_X x).toReal
    have hMy_pos : 0 < M_y := by
      obtain ⟨x₀, hx₀⟩ := suppFinset_nonempty (posteriorPMF P_X W y)
      exact (div_pos (toReal_pos_of_mem_suppFinset hx₀)
        (toReal_pos_of_support_subset (posteriorPMF_support_subset P_X W y) hx₀)).trans_le
        (Finset.le_sup' (fun x ↦ (posteriorPMF P_X W y x).toReal / (P_X x).toReal) hx₀)
    rw [pmfRenyiDiv_top, Real.exp_log hMy_pos]
    have hratio : ∀ x ∈ suppFinset (posteriorPMF P_X W y),
        (channelOutputPMF P_X W y).toReal * ((posteriorPMF P_X W y x).toReal / (P_X x).toReal) =
          (W x y).toReal := fun x hx ↦ by
      have hPx_pos : 0 < (P_X x).toReal :=
        toReal_pos_of_support_subset (posteriorPMF_support_subset P_X W y) hx
      rw [← mul_div_assoc, channelOutputPMF_mul_posteriorPMF_toReal,
        mul_div_cancel_right₀ _ hPx_pos.ne']
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun x hx ↦ ?_
      have hxP : P_X x ≠ 0 := by simpa [PMF.mem_support_iff] using hx
      by_cases hW : W x y = 0
      · rw [hW, ENNReal.toReal_zero]
        exact mul_nonneg hy_pos.le hMy_pos.le
      · have hxpost : x ∈ suppFinset (posteriorPMF P_X W y) :=
          (mem_suppFinset_posteriorPMF_iff hy_ne).2 ⟨hW, hxP⟩
        rw [← hratio x hxpost]
        exact mul_le_mul_of_nonneg_left
          (Finset.le_sup' (fun x' ↦ (posteriorPMF P_X W y x').toReal / (P_X x').toReal) hxpost)
          hy_pos.le
    · rw [← le_div_iff₀' hy_pos]
      refine Finset.sup'_le _ _ fun x hx ↦ ?_
      rw [le_div_iff₀' hy_pos, hratio x hx]
      have hx_mem : x ∈ (Set.toFinite P_X.support).toFinset := by
        rw [Set.Finite.mem_toFinset]
        exact posteriorPMF_support_subset P_X W y
          ((PMF.mem_support_iff _ _).2 (mem_suppFinset_iff.1 hx))
      exact Finset.le_sup' (fun x' ↦ (W x' y).toReal) hx_mem
  · intro y _ hy
    rw [mem_suppFinset_iff, Classical.not_not, channelOutputPMF_eq_zero_iff] at hy
    refine le_antisymm (Finset.sup'_le _ _ fun x hx ↦ ?_) ?_
    · have hxP : P_X x ≠ 0 := by simpa [PMF.mem_support_iff] using hx
      have hW0 : W x y = 0 := (mul_eq_zero.1 (hy x)).resolve_right hxP
      simp [hW0]
    · obtain ⟨x₀, hx₀⟩ := P_X.support_nonempty
      exact ENNReal.toReal_nonneg.trans
        (Finset.le_sup' (fun x' ↦ (W x' y).toReal) ((Set.Finite.mem_toFinset _).2 hx₀))

/-- Full extended-order bridge between `InformationTheory.channelSibsonMutualInfo` and
`InformationTheory.sibsonMutualInfo` via `ProbabilityTheory.Kernel.ofPMF`. -/
theorem ofReal_channelSibsonMutualInfo_eq_sibsonMutualInfo [Finite X] [Finite Y]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (α : ℝ≥0∞) (P_X : PMF X) (W : DiscreteChannel X Y) :
    ENNReal.ofReal (channelSibsonMutualInfo α P_X W) =
      sibsonMutualInfo α P_X.toMeasure (Kernel.ofPMF W) := by
  have hker : discreteChannelToKernel W = Kernel.ofPMF W := by
    ext x s hs
    rw [discreteChannelToKernel_apply, Kernel.ofPMF_apply]
  rw [← hker]
  exact ofReal_channelSibsonMutualInfo α P_X W

end SibsonPosteriorDecompositions

/-! ### Section IV: Joint $\tilde{f}$-Mean Information Gain, Optimal Soft Decision, and Theorem 1 -/

section Theorem1Leakage

variable {X Y : Type*}

/-- Joint $\tilde{f}$-mean information gain
$\tilde{D}_\alpha(\mathbf{P}_{\hat{X}|Y=y} \Vert \mathbf{P}_X \mid
  \mathbf{P}_{Y|X} \otimes \mathbf{P}_X)$ across extended orders $\alpha \in [0, \infty]$
(equations `\label{eq:GainSibson}`, and `\label{eq:MaxErrExp}`). -/
def jointFTildeInfoGain [Fintype X] [Fintype Y] (α : ℝ≥0∞) (P_XHat_given_Y : DiscreteChannel Y X)
    (P_X : PMF X) (W : DiscreteChannel X Y) : ℝ :=
  if α = 0 then
    (suppFinset (channelOutputPMF P_X W)).inf'
      (suppFinset_nonempty (channelOutputPMF P_X W))
      fun y ↦ fTildeInfoGain 0 (P_XHat_given_Y y) P_X (posteriorPMF P_X W y)
  else if α = 1 then
    ∑ y ∈ suppFinset (channelOutputPMF P_X W),
      (channelOutputPMF P_X W y).toReal *
        fTildeInfoGain 1 (P_XHat_given_Y y) P_X (posteriorPMF P_X W y)
  else if α = ∞ then
    Real.log (∑ xy ∈ suppFinset (channelJointPMF P_X W),
      (channelJointPMF P_X W xy).toReal *
        ((P_XHat_given_Y xy.2 xy.1).toReal / (P_X xy.1).toReal))
  else
    let r := α.toReal
    (r / (r - 1)) * Real.log (∑ xy ∈ suppFinset (channelJointPMF P_X W),
      (channelJointPMF P_X W xy).toReal *
        ((P_XHat_given_Y xy.2 xy.1).toReal / (P_X xy.1).toReal) ^ ((r - 1) / r))

/-- Definitional unfolding of `jointFTildeInfoGain`. -/
theorem jointFTildeInfoGain_def [Fintype X] [Fintype Y] (α : ℝ≥0∞)
    (P_XHat_given_Y : DiscreteChannel Y X) (P_X : PMF X) (W : DiscreteChannel X Y) :
    jointFTildeInfoGain α P_XHat_given_Y P_X W =
      if α = 0 then
        (suppFinset (channelOutputPMF P_X W)).inf'
          (suppFinset_nonempty (channelOutputPMF P_X W))
          fun y ↦ fTildeInfoGain 0 (P_XHat_given_Y y) P_X (posteriorPMF P_X W y)
      else if α = 1 then
        ∑ y ∈ suppFinset (channelOutputPMF P_X W),
          (channelOutputPMF P_X W y).toReal *
            fTildeInfoGain 1 (P_XHat_given_Y y) P_X (posteriorPMF P_X W y)
      else if α = ∞ then
        Real.log (∑ xy ∈ suppFinset (channelJointPMF P_X W),
          (channelJointPMF P_X W xy).toReal *
            ((P_XHat_given_Y xy.2 xy.1).toReal / (P_X xy.1).toReal))
      else
        let r := α.toReal
        (r / (r - 1)) * Real.log (∑ xy ∈ suppFinset (channelJointPMF P_X W),
          (channelJointPMF P_X W xy).toReal *
            ((P_XHat_given_Y xy.2 xy.1).toReal / (P_X xy.1).toReal) ^ ((r - 1) / r)) := (rfl)

@[simp, grind =]
theorem jointFTildeInfoGain_zero [Fintype X] [Fintype Y] (P_XHat_given_Y : DiscreteChannel Y X)
    (P_X : PMF X) (W : DiscreteChannel X Y) :
    jointFTildeInfoGain 0 P_XHat_given_Y P_X W =
      (suppFinset (channelOutputPMF P_X W)).inf'
        (suppFinset_nonempty (channelOutputPMF P_X W))
        fun y ↦ fTildeInfoGain 0 (P_XHat_given_Y y) P_X (posteriorPMF P_X W y) := by
  simp [jointFTildeInfoGain_def]

@[simp, grind =]
theorem jointFTildeInfoGain_one [Fintype X] [Fintype Y] (P_XHat_given_Y : DiscreteChannel Y X)
    (P_X : PMF X) (W : DiscreteChannel X Y) :
    jointFTildeInfoGain 1 P_XHat_given_Y P_X W =
      ∑ y ∈ suppFinset (channelOutputPMF P_X W),
        (channelOutputPMF P_X W y).toReal *
          fTildeInfoGain 1 (P_XHat_given_Y y) P_X (posteriorPMF P_X W y) := by
  simp [jointFTildeInfoGain_def]

private lemma joint_sum_eq_sum_output_posterior [Fintype X] [Fintype Y] (P_X : PMF X)
    (W : DiscreteChannel X Y) (g : X → Y → ℝ) :
    (∑ xy ∈ suppFinset (channelJointPMF P_X W),
      (channelJointPMF P_X W xy).toReal * g xy.1 xy.2) =
      ∑ y ∈ suppFinset (channelOutputPMF P_X W), (channelOutputPMF P_X W y).toReal *
        ∑ x ∈ suppFinset (posteriorPMF P_X W y), (posteriorPMF P_X W y x).toReal * g x y := by
  rw [sum_suppFinset_toReal_mul, Fintype.sum_prod_type, Finset.sum_comm]
  symm
  rw [← Finset.sum_subset (Finset.subset_univ (suppFinset (channelOutputPMF P_X W)))]
  · refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hy_ne : channelOutputPMF P_X W y ≠ 0 := mem_suppFinset_iff.1 hy
    rw [Finset.mul_sum,
      ← Finset.sum_subset (Finset.subset_univ (suppFinset (posteriorPMF P_X W y)))]
    · refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← mul_assoc, channelOutputPMF_mul_posteriorPMF_toReal, channelJointPMF_apply,
        ENNReal.toReal_mul, mul_comm (P_X x).toReal]
    · intro x _ hx
      rw [mem_suppFinset_posteriorPMF_iff hy_ne, not_and_or, not_ne_iff, not_ne_iff] at hx
      rcases hx with hxy0 | hx0
      · simp [channelJointPMF_apply, hxy0]
      · simp [channelJointPMF_apply, hx0]
  · intro y _ hy
    rw [mem_suppFinset_iff, Classical.not_not, channelOutputPMF_eq_zero_iff] at hy
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    rcases mul_eq_zero.1 (hy x) with hxy0 | hx0
    · simp [channelJointPMF_apply, hxy0]
    · simp [channelJointPMF_apply, hx0]

/-- Boundary form of `jointFTildeInfoGain` at $\alpha = 0$: the nested
output/posterior infimum agrees with the log-infimum over `suppFinset (channelJointPMF P_X W)`. -/
theorem jointFTildeInfoGain_zero_eq_log_inf_joint [Fintype X] [Fintype Y]
    (P_XHat_given_Y : DiscreteChannel Y X) (P_X : PMF X) (W : DiscreteChannel X Y)
    (hsupp : ∀ y ∈ suppFinset (channelOutputPMF P_X W),
      (posteriorPMF P_X W y).support ⊆ (P_XHat_given_Y y).support) :
    jointFTildeInfoGain 0 P_XHat_given_Y P_X W =
      Real.log ((suppFinset (channelJointPMF P_X W)).inf'
        (suppFinset_nonempty (channelJointPMF P_X W))
        fun xy ↦ (P_XHat_given_Y xy.2 xy.1).toReal / (P_X xy.1).toReal) := by
  have hmem_pair {xy : X × Y} (hxy : xy ∈ suppFinset (channelJointPMF P_X W)) :
      xy.2 ∈ suppFinset (channelOutputPMF P_X W) ∧
        xy.1 ∈ suppFinset (posteriorPMF P_X W xy.2) := by
    obtain ⟨hPx, hW⟩ := mem_suppFinset_channelJointPMF_iff.1 hxy
    have hy_ne : channelOutputPMF P_X W xy.2 ≠ 0 := fun hy0 ↦
      mul_ne_zero hW hPx ((channelOutputPMF_eq_zero_iff.1 hy0) xy.1)
    exact ⟨mem_suppFinset_iff.2 hy_ne, (mem_suppFinset_posteriorPMF_iff hy_ne).2 ⟨hW, hPx⟩⟩
  have hpos_post {y : Y} (hy : y ∈ suppFinset (channelOutputPMF P_X W)) :
      0 < (suppFinset (posteriorPMF P_X W y)).inf'
        (suppFinset_nonempty (posteriorPMF P_X W y))
        fun x ↦ (P_XHat_given_Y y x).toReal / (P_X x).toReal :=
    (Finset.lt_inf'_iff _).2 fun x hx ↦
      div_pos (toReal_pos_of_support_subset (hsupp y hy) hx)
        (toReal_pos_of_support_subset (posteriorPMF_support_subset P_X W y) hx)
  have hpos_joint :
      0 < (suppFinset (channelJointPMF P_X W)).inf'
        (suppFinset_nonempty (channelJointPMF P_X W))
        fun xy ↦ (P_XHat_given_Y xy.2 xy.1).toReal / (P_X xy.1).toReal :=
    (Finset.lt_inf'_iff _).2 fun xy hxy ↦ by
      obtain ⟨hy, hx⟩ := hmem_pair hxy
      exact div_pos (toReal_pos_of_support_subset (hsupp xy.2 hy) hx)
        (toReal_pos_of_support_subset (posteriorPMF_support_subset P_X W xy.2) hx)
  rw [jointFTildeInfoGain_zero]
  refine le_antisymm ?_ ?_
  · obtain ⟨xy₀, hxy₀_mem, hxy₀_eq⟩ := Finset.exists_mem_eq_inf'
      (suppFinset_nonempty (channelJointPMF P_X W))
      (fun xy ↦ (P_XHat_given_Y xy.2 xy.1).toReal / (P_X xy.1).toReal)
    obtain ⟨hy₀, hx₀⟩ := hmem_pair hxy₀_mem
    calc
      (suppFinset (channelOutputPMF P_X W)).inf' (suppFinset_nonempty (channelOutputPMF P_X W))
          (fun y ↦ fTildeInfoGain 0 (P_XHat_given_Y y) P_X (posteriorPMF P_X W y))
        ≤ fTildeInfoGain 0 (P_XHat_given_Y xy₀.2) P_X (posteriorPMF P_X W xy₀.2) :=
          Finset.inf'_le _ hy₀
      _ = Real.log ((suppFinset (posteriorPMF P_X W xy₀.2)).inf'
            (suppFinset_nonempty (posteriorPMF P_X W xy₀.2))
            fun x ↦ (P_XHat_given_Y xy₀.2 x).toReal / (P_X x).toReal) :=
          fTildeInfoGain_zero _ _ _
      _ ≤ Real.log ((suppFinset (channelJointPMF P_X W)).inf'
            (suppFinset_nonempty (channelJointPMF P_X W))
            fun xy ↦ (P_XHat_given_Y xy.2 xy.1).toReal / (P_X xy.1).toReal) := by
          refine Real.log_le_log (hpos_post hy₀) ?_
          rw [hxy₀_eq]
          exact Finset.inf'_le (fun x ↦ (P_XHat_given_Y xy₀.2 x).toReal / (P_X x).toReal) hx₀
  · refine Finset.le_inf' _ _ fun y hy ↦ ?_
    rw [fTildeInfoGain_zero]
    refine Real.log_le_log hpos_joint (Finset.le_inf' _ _ fun x hx ↦ ?_)
    have hy_ne : channelOutputPMF P_X W y ≠ 0 := mem_suppFinset_iff.1 hy
    obtain ⟨hW, hPx⟩ := (mem_suppFinset_posteriorPMF_iff hy_ne).1 hx
    have hxy : (x, y) ∈ suppFinset (channelJointPMF P_X W) :=
      mem_suppFinset_channelJointPMF_iff.2 ⟨hPx, hW⟩
    exact Finset.inf'_le
      (fun xy : X × Y ↦ (P_XHat_given_Y xy.2 xy.1).toReal / (P_X xy.1).toReal) hxy

/-- Boundary form of `jointFTildeInfoGain` at $\alpha = 1$: the nested
output/posterior sum agrees with the joint expectation over
`suppFinset (channelJointPMF P_X W)`. -/
theorem jointFTildeInfoGain_one_eq_sum_joint [Fintype X] [Fintype Y]
    (P_XHat_given_Y : DiscreteChannel Y X) (P_X : PMF X) (W : DiscreteChannel X Y) :
    jointFTildeInfoGain 1 P_XHat_given_Y P_X W =
      ∑ xy ∈ suppFinset (channelJointPMF P_X W),
        (channelJointPMF P_X W xy).toReal *
          Real.log ((P_XHat_given_Y xy.2 xy.1).toReal / (P_X xy.1).toReal) := by
  rw [jointFTildeInfoGain_one, joint_sum_eq_sum_output_posterior P_X W
    (fun x y ↦ Real.log ((P_XHat_given_Y y x).toReal / (P_X x).toReal))]
  simp only [fTildeInfoGain_one]

@[simp, grind =]
theorem jointFTildeInfoGain_top [Fintype X] [Fintype Y] (P_XHat_given_Y : DiscreteChannel Y X)
    (P_X : PMF X) (W : DiscreteChannel X Y) :
    jointFTildeInfoGain ∞ P_XHat_given_Y P_X W =
      Real.log (∑ xy ∈ suppFinset (channelJointPMF P_X W),
        (channelJointPMF P_X W xy).toReal *
          ((P_XHat_given_Y xy.2 xy.1).toReal / (P_X xy.1).toReal)) := by
  simp [jointFTildeInfoGain_def]

theorem jointFTildeInfoGain_of_ne [Fintype X] [Fintype Y] {α : ℝ≥0∞} (h0 : α ≠ 0) (h1 : α ≠ 1)
    (htop : α ≠ ∞) (P_XHat_given_Y : DiscreteChannel Y X) (P_X : PMF X) (W : DiscreteChannel X Y) :
    jointFTildeInfoGain α P_XHat_given_Y P_X W =
      (α.toReal / (α.toReal - 1)) * Real.log (∑ xy ∈ suppFinset (channelJointPMF P_X W),
        (channelJointPMF P_X W xy).toReal *
          ((P_XHat_given_Y xy.2 xy.1).toReal / (P_X xy.1).toReal) ^
            ((α.toReal - 1) / α.toReal)) := by
  simp [jointFTildeInfoGain_def, h0, h1, htop]

theorem jointFTildeInfoGain_ofReal [Fintype X] [Fintype Y] {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≠ 1)
    (P_XHat_given_Y : DiscreteChannel Y X) (P_X : PMF X) (W : DiscreteChannel X Y) :
    jointFTildeInfoGain (ENNReal.ofReal α) P_XHat_given_Y P_X W =
      (α / (α - 1)) * Real.log (∑ xy ∈ suppFinset (channelJointPMF P_X W),
        (channelJointPMF P_X W xy).toReal *
          ((P_XHat_given_Y xy.2 xy.1).toReal / (P_X xy.1).toReal) ^ ((α - 1) / α)) := by
  have h0 : ENNReal.ofReal α ≠ 0 := (ENNReal.ofReal_pos.2 hα₀).ne'
  have h1 : ENNReal.ofReal α ≠ 1 := by
    rw [ne_eq, ENNReal.ofReal_eq_one]; exact hα₁
  rw [jointFTildeInfoGain_of_ne h0 h1 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hα₀.le]

/-- **Equation (8)**: for $\alpha \in (0, 1) \cup (1, \infty)$, the joint
$\tilde{f}$-mean information gain is the full sum over $X \times Y$. -/
theorem jointFTildeInfoGain_ofReal_eq_sum_univ [Fintype X] [Fintype Y] {α : ℝ} (hα₀ : 0 < α)
    (hα₁ : α ≠ 1) (P_XHat_given_Y : DiscreteChannel Y X) (P_X : PMF X) (W : DiscreteChannel X Y) :
    jointFTildeInfoGain (ENNReal.ofReal α) P_XHat_given_Y P_X W =
      (α / (α - 1)) * Real.log (∑ x : X, ∑ y : Y,
        (W x y).toReal * (P_X x).toReal *
          ((P_XHat_given_Y y x).toReal / (P_X x).toReal) ^ ((α - 1) / α)) := by
  rw [jointFTildeInfoGain_ofReal hα₀ hα₁, sum_suppFinset_toReal_mul, Fintype.sum_prod_type]
  congr 2
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  rw [channelJointPMF_apply, ENNReal.toReal_mul, mul_comm (P_X x).toReal]

/-- **Equivalence of Equations (7) and (8)**: for $\alpha \in (0, 1) \cup (1, \infty)$ and any
soft decision
$\mathbf{P}_{\hat{X}|Y}$ satisfying $\mathbf{P}_{X|Y=y} \ll \mathbf{P}_{\hat{X}|Y=y}$ for all
$y \in \mathrm{supp}(P_Y)$, the joint $\tilde{f}$-mean information gain equals the $\tilde{f}$-mean
under $\mathbf{P}_Y$ of the $Y$-elementary $\tilde{f}$-mean information gain. -/
theorem jointFTildeInfoGain_ofReal_eq_fTildeMean [Fintype X] [Fintype Y] {α : ℝ} (hα₀ : 0 < α)
    (hα₁ : α ≠ 1) (P_XHat_given_Y : DiscreteChannel Y X) (P_X : PMF X) (W : DiscreteChannel X Y)
    (hsupp : ∀ y ∈ suppFinset (channelOutputPMF P_X W),
      (posteriorPMF P_X W y).support ⊆ (P_XHat_given_Y y).support) :
    jointFTildeInfoGain (ENNReal.ofReal α) P_XHat_given_Y P_X W =
      (α / (α - 1)) * Real.log (∑ y ∈ suppFinset (channelOutputPMF P_X W),
        (channelOutputPMF P_X W y).toReal *
          Real.exp (((α - 1) / α) *
            fTildeInfoGain (ENNReal.ofReal α) (P_XHat_given_Y y) P_X (posteriorPMF P_X W y))) := by
  rw [jointFTildeInfoGain_ofReal_eq_sum_univ hα₀ hα₁, Finset.sum_comm]
  congr 2
  rw [← Finset.sum_subset (Finset.subset_univ (suppFinset (channelOutputPMF P_X W)))]
  · refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hy_ne : channelOutputPMF P_X W y ≠ 0 := mem_suppFinset_iff.1 hy
    set S_y : ℝ := ∑ x ∈ suppFinset (posteriorPMF P_X W y),
      (posteriorPMF P_X W y x).toReal *
        ((P_XHat_given_Y y x).toReal / (P_X x).toReal) ^ ((α - 1) / α)
    obtain ⟨x₀, hx₀⟩ := suppFinset_nonempty (posteriorPMF P_X W y)
    have hSy_pos : 0 < S_y :=
      (mul_pos (toReal_pos_of_mem_suppFinset hx₀)
        (Real.rpow_pos_of_pos
          (div_pos (toReal_pos_of_support_subset (hsupp y hy) hx₀)
            (toReal_pos_of_support_subset (posteriorPMF_support_subset P_X W y) hx₀))
          _)).trans_le
        (Finset.single_le_sum (fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg
          (Real.rpow_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) _)) hx₀)
    rw [fTildeInfoGain_ofReal hα₀ hα₁ (P_XHat_given_Y y) P_X (posteriorPMF P_X W y)]
    have hexp : ((α - 1) / α) * ((α / (α - 1)) * Real.log S_y) = Real.log S_y := by
      field_simp [hα₀.ne', sub_ne_zero.2 hα₁]
    rw [hexp, Real.exp_log hSy_pos, Finset.mul_sum,
      ← Finset.sum_subset (Finset.subset_univ (suppFinset (posteriorPMF P_X W y)))]
    · refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← mul_assoc, channelOutputPMF_mul_posteriorPMF_toReal]
    · intro x _ hx
      rw [mem_suppFinset_posteriorPMF_iff hy_ne, not_and_or, not_ne_iff, not_ne_iff] at hx
      rcases hx with hxy0 | hx0
      · simp [hxy0]
      · simp [hx0]
  · intro y _ hy
    rw [mem_suppFinset_iff, Classical.not_not, channelOutputPMF_eq_zero_iff] at hy
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    have hxy0 : (W x y).toReal * (P_X x).toReal = 0 := by
      rw [← ENNReal.toReal_mul, hy x, ENNReal.toReal_zero]
    rw [hxy0, zero_mul]

/-- **Joint $\tilde{f}$-mean representation of Equation (8) (`\label{eq:MaxErrExp}`, line 352)**:
for $\alpha \in (0, 1) \cup (1, \infty)$ and any soft decision $\mathbf{P}_{\hat{X}|Y}$
supported on $\mathrm{supp}(\mathbf{P}_{Y|X} \otimes \mathbf{P}_X)$,
$$\tilde{D}_\alpha(\mathbf{P}_{\hat{X}|Y=y} \Vert \mathbf{P}_X \mid
    \mathbf{P}_{Y|X} \otimes \mathbf{P}_X) =
  \tilde{f}_\alpha^{-1}\Big(\mathbb{E}_{P_{Y|X} \otimes P_X}\big[
    \tilde{f}_\alpha\big(\tilde{D}_\alpha(P_{\hat{X}|Y}(x|y) \Vert P_X(x))\big)\big]\Big).$$
-/
theorem jointFTildeInfoGain_ofReal_eq_fTildeMean_joint [Fintype X] [Fintype Y] {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≠ 1) (P_XHat_given_Y : DiscreteChannel Y X) (P_X : PMF X)
    (W : DiscreteChannel X Y)
    (hsupp : ∀ xy ∈ suppFinset (channelJointPMF P_X W), P_XHat_given_Y xy.2 xy.1 ≠ 0) :
    jointFTildeInfoGain (ENNReal.ofReal α) P_XHat_given_Y P_X W =
      fTildeMean α (channelJointPMF P_X W)
        (fun xy ↦ elemInfoGain (P_XHat_given_Y xy.2) P_X xy.1) := by
  rw [jointFTildeInfoGain_ofReal hα₀ hα₁, fTildeMean_def, fTildeExpInv_def]
  congr 2
  refine Finset.sum_congr rfl fun xy hxy ↦ ?_
  have hPx : P_X xy.1 ≠ 0 := (mem_suppFinset_channelJointPMF_iff.1 hxy).1
  have hΦpos : 0 < (P_XHat_given_Y xy.2 xy.1).toReal :=
    ENNReal.toReal_pos (hsupp xy hxy) ((P_XHat_given_Y xy.2).apply_ne_top xy.1)
  have hPpos : 0 < (P_X xy.1).toReal := ENNReal.toReal_pos hPx (P_X.apply_ne_top xy.1)
  rw [fTildeExp_def, elemInfoGain_def, Real.rpow_def_of_pos (div_pos hΦpos hPpos),
    mul_comm (Real.log ((P_XHat_given_Y xy.2 xy.1).toReal / (P_X xy.1).toReal))]

/-- Extended-real joint $\tilde{f}$-mean information gain taking values in `EReal`, returning `⊥`
($-\infty$) on boundary soft decisions where $\log 0 = -\infty$. Enables maximizing over **all**
soft decision channels `DiscreteChannel Y X` without any support restriction. -/
def jointFTildeInfoGainEReal [Fintype X] [Fintype Y] (α : ℝ≥0∞)
    (P_XHat_given_Y : DiscreteChannel Y X) (P_X : PMF X) (W : DiscreteChannel X Y) : EReal :=
  if α ≤ 1 then
    @ite EReal (∀ y ∈ suppFinset (channelOutputPMF P_X W),
        (posteriorPMF P_X W y).support ⊆ (P_XHat_given_Y y).support)
      (Classical.propDecidable _)
      (jointFTildeInfoGain α P_XHat_given_Y P_X W : EReal) ⊥
  else
    @ite EReal (∃ xy ∈ suppFinset (channelJointPMF P_X W), P_XHat_given_Y xy.2 xy.1 ≠ 0)
      (Classical.propDecidable _)
      (jointFTildeInfoGain α P_XHat_given_Y P_X W : EReal) ⊥

/-- Definitional unfolding of `jointFTildeInfoGainEReal`. -/
theorem jointFTildeInfoGainEReal_def [Fintype X] [Fintype Y] (α : ℝ≥0∞)
    (P_XHat_given_Y : DiscreteChannel Y X) (P_X : PMF X) (W : DiscreteChannel X Y) :
    jointFTildeInfoGainEReal α P_XHat_given_Y P_X W =
      if α ≤ 1 then
        @ite EReal (∀ y ∈ suppFinset (channelOutputPMF P_X W),
            (posteriorPMF P_X W y).support ⊆ (P_XHat_given_Y y).support)
          (Classical.propDecidable _)
          (jointFTildeInfoGain α P_XHat_given_Y P_X W : EReal) ⊥
      else
        @ite EReal (∃ xy ∈ suppFinset (channelJointPMF P_X W), P_XHat_given_Y xy.2 xy.1 ≠ 0)
          (Classical.propDecidable _)
          (jointFTildeInfoGain α P_XHat_given_Y P_X W : EReal) ⊥ := (rfl)

/-- The optimal soft decision channel $\mathbf{P}_{\hat{X}|Y}^* : Y \to \triangle_X$ of Theorem
1. -/
def optimalSoftDecision [Fintype X] (α : ℝ≥0∞) (P_X : PMF X) (W : DiscreteChannel X Y)
    (y : Y) : PMF X :=
  optimalTiltedPMF α (posteriorPMF P_X W y) P_X (posteriorPMF_support_subset P_X W y)

/-- Definitional unfolding of `optimalSoftDecision`. -/
theorem optimalSoftDecision_def [Fintype X] (α : ℝ≥0∞) (P_X : PMF X) (W : DiscreteChannel X Y)
    (y : Y) :
    optimalSoftDecision α P_X W y =
      optimalTiltedPMF α (posteriorPMF P_X W y) P_X (posteriorPMF_support_subset P_X W y) := (rfl)

/-- **Maximizer formula in Theorem 1 (line 335)**: for finite orders $\alpha \in (0, \infty)$. -/
theorem optimalSoftDecision_ofReal_toReal [Fintype X] {α : ℝ} (hα₀ : 0 < α) (P_X : PMF X)
    (W : DiscreteChannel X Y) (y : Y) (x : X) :
    (optimalSoftDecision (ENNReal.ofReal α) P_X W y x).toReal =
      ((posteriorPMF P_X W y x).toReal ^ α / (P_X x).toReal ^ (α - 1)) /
        ∑ x' : X, ((posteriorPMF P_X W y x').toReal ^ α / (P_X x').toReal ^ (α - 1)) :=
  optimalTiltedPMF_ofReal_toReal hα₀ (posteriorPMF P_X W y) P_X
    (posteriorPMF_support_subset P_X W y) x

/-- Explicit channel-prior formula for $P_{\hat{X}|Y}^*(x|y)$ at any active output
$y \in \mathrm{supp}(P_Y)$ and $\alpha \in (0, \infty)$:
$$P_{\hat{X}|Y}^*(x|y) =
  \frac{P_X(x) P_{Y|X}^\alpha(y|x)}{\sum_{x' \in X} P_X(x') P_{Y|X}^\alpha(y|x')}.$$ -/
theorem optimalSoftDecision_ofReal_toReal_of_ne_zero [Fintype X] {α : ℝ} (hα₀ : 0 < α)
    (P_X : PMF X) (W : DiscreteChannel X Y) {y : Y} (hy : channelOutputPMF P_X W y ≠ 0)
    (x : X) :
    (optimalSoftDecision (ENNReal.ofReal α) P_X W y x).toReal =
      ((P_X x).toReal * (W x y).toReal ^ α) /
        ∑ x' : X, (P_X x').toReal * (W x' y).toReal ^ α := by
  have hy_pos : 0 < (channelOutputPMF P_X W y).toReal :=
    ENNReal.toReal_pos hy ((channelOutputPMF P_X W).apply_ne_top y)
  have hterm : ∀ z : X,
      (posteriorPMF P_X W y z).toReal ^ α / (P_X z).toReal ^ (α - 1) =
        ((P_X z).toReal * (W z y).toReal ^ α) / (channelOutputPMF P_X W y).toReal ^ α := by
    intro z
    rw [posteriorPMF_toReal_of_ne_zero hy z]
    by_cases hPz : P_X z = 0
    · simp [hPz, Real.zero_rpow hα₀.ne']
    · have hPz_pos : 0 < (P_X z).toReal := ENNReal.toReal_pos hPz (P_X.apply_ne_top z)
      rw [Real.div_rpow (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) hy_pos.le,
        Real.mul_rpow ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
      have hpow : (P_X z).toReal ^ α / (P_X z).toReal ^ (α - 1) = (P_X z).toReal := by
        rw [← Real.rpow_sub hPz_pos, sub_sub_cancel, Real.rpow_one]
      calc
        ((W z y).toReal ^ α * (P_X z).toReal ^ α / (channelOutputPMF P_X W y).toReal ^ α) /
            (P_X z).toReal ^ (α - 1)
          = ((P_X z).toReal ^ α / (P_X z).toReal ^ (α - 1)) * (W z y).toReal ^ α /
              (channelOutputPMF P_X W y).toReal ^ α := by ring
        _ = ((P_X z).toReal * (W z y).toReal ^ α) / (channelOutputPMF P_X W y).toReal ^ α := by
            rw [hpow]
  rw [optimalSoftDecision_ofReal_toReal hα₀ P_X W y x, hterm x]
  simp_rw [hterm]
  rw [← Finset.sum_div, div_div_div_cancel_right₀ (Real.rpow_pos_of_pos hy_pos α).ne']

/-- Support of `optimalSoftDecision α P_X W y` coincides with the support of `posteriorPMF P_X W y`
for all $\alpha \in [0, \infty)$. -/
theorem support_optimalSoftDecision [Fintype X] {α : ℝ≥0∞} (hαtop : α ≠ ∞) (P_X : PMF X)
    (W : DiscreteChannel X Y) (y : Y) :
    (optimalSoftDecision α P_X W y).support = (posteriorPMF P_X W y).support :=
  support_optimalTiltedPMF hαtop (posteriorPMF P_X W y) P_X (posteriorPMF_support_subset P_X W y)

/-- **Theorem 1, Equation (5) (`\label{eq:GainDiv}`, attainment)**: for all $\alpha \in [0, \infty]$
and $y \in Y$. -/
theorem fTildeInfoGain_optimalSoftDecision_eq_pmfRenyiDiv [Fintype X] (α : ℝ≥0∞) (P_X : PMF X)
    (W : DiscreteChannel X Y) (y : Y) :
    fTildeInfoGain α (optimalSoftDecision α P_X W y) P_X (posteriorPMF P_X W y) =
      pmfRenyiDiv α (posteriorPMF P_X W y) P_X :=
  fTildeInfoGain_optimalTiltedPMF α (posteriorPMF P_X W y) P_X (posteriorPMF_support_subset P_X W y)

/-- **Theorem 1, Equation (5) (`\label{eq:GainDiv}`, `IsGreatest` form in `ℝ`)**. -/
theorem isGreatest_elementaryAlphaLeakage [Fintype X] {α : ℝ≥0∞} (hαtop : α ≠ ∞) (P_X : PMF X)
    (W : DiscreteChannel X Y) (y : Y) :
    IsGreatest ((fun Φ : PMF X ↦ fTildeInfoGain α Φ P_X (posteriorPMF P_X W y)) ''
        {Φ : PMF X | (posteriorPMF P_X W y).support ⊆ Φ.support})
      (pmfRenyiDiv α (posteriorPMF P_X W y) P_X) :=
  isGreatest_fTildeInfoGain hαtop (posteriorPMF P_X W y) P_X (posteriorPMF_support_subset P_X W y)

/-- **Theorem 1, Equation (5) (`\label{eq:GainDiv}`, `sSup` form in `ℝ`)**. -/
theorem csSup_elementaryAlphaLeakage_eq_pmfRenyiDiv [Fintype X] {α : ℝ≥0∞} (hαtop : α ≠ ∞)
    (P_X : PMF X) (W : DiscreteChannel X Y) (y : Y) :
    sSup ((fun Φ : PMF X ↦ fTildeInfoGain α Φ P_X (posteriorPMF P_X W y)) ''
        {Φ : PMF X | (posteriorPMF P_X W y).support ⊆ Φ.support}) =
      pmfRenyiDiv α (posteriorPMF P_X W y) P_X :=
  (isGreatest_elementaryAlphaLeakage hαtop P_X W y).csSup_eq

/-- **Theorem 1, Equation (5) at $\alpha = \infty$ (`IsGreatest` form in `ℝ`)**. -/
theorem isGreatest_elementaryAlphaLeakage_top [Fintype X] (P_X : PMF X) (W : DiscreteChannel X Y)
    (y : Y) :
    IsGreatest (Set.range fun Φ : PMF X ↦ fTildeInfoGain ∞ Φ P_X (posteriorPMF P_X W y))
      (pmfRenyiDiv ∞ (posteriorPMF P_X W y) P_X) :=
  isGreatest_fTildeInfoGain_top (posteriorPMF P_X W y) P_X (posteriorPMF_support_subset P_X W y)

/-- **Theorem 1, Equation (5) (`\label{eq:GainDiv}`, unrestricted simplex `IsGreatest` in
`EReal`)** for all $\alpha \in [0, \infty]$. -/
theorem isGreatest_elementaryAlphaLeakageEReal [Fintype X] (α : ℝ≥0∞) (P_X : PMF X)
    (W : DiscreteChannel X Y) (y : Y) :
    IsGreatest (Set.range fun Φ : PMF X ↦ fTildeInfoGainEReal α Φ P_X (posteriorPMF P_X W y))
      (pmfRenyiDiv α (posteriorPMF P_X W y) P_X : EReal) :=
  isGreatest_fTildeInfoGainEReal α (posteriorPMF P_X W y) P_X (posteriorPMF_support_subset P_X W y)

/-- Monotonicity of the finite-order $\tilde{f}$-mean over `suppFinset Q`. -/
theorem fTildeMean_suppFinset_mono [Fintype Y] {r : ℝ} (hr₀ : 0 < r) (hr₁ : r ≠ 1) (Q : PMF Y)
    {g₁ g₂ : Y → ℝ} (hle : ∀ y ∈ suppFinset Q, g₁ y ≤ g₂ y) :
    (r / (r - 1)) * Real.log (∑ y ∈ suppFinset Q,
        (Q y).toReal * Real.exp (((r - 1) / r) * g₁ y)) ≤
      (r / (r - 1)) * Real.log (∑ y ∈ suppFinset Q,
        (Q y).toReal * Real.exp (((r - 1) / r) * g₂ y)) := by
  obtain ⟨y₀, hy₀⟩ := suppFinset_nonempty Q
  have hpos (g : Y → ℝ) :
      0 < ∑ y ∈ suppFinset Q, (Q y).toReal * Real.exp (((r - 1) / r) * g y) :=
    (mul_pos (toReal_pos_of_mem_suppFinset hy₀) (Real.exp_pos _)).trans_le
      (Finset.single_le_sum (fun y _ ↦ mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le) hy₀)
  rcases lt_or_gt_of_ne hr₁ with hlt | hgt
  · have hc_neg : (r - 1) / r < 0 := div_neg_of_neg_of_pos (sub_lt_zero.2 hlt) hr₀
    have hd_neg : r / (r - 1) < 0 := div_neg_of_pos_of_neg hr₀ (sub_lt_zero.2 hlt)
    have hsum : (∑ y ∈ suppFinset Q, (Q y).toReal * Real.exp (((r - 1) / r) * g₂ y)) ≤
        ∑ y ∈ suppFinset Q, (Q y).toReal * Real.exp (((r - 1) / r) * g₁ y) :=
      Finset.sum_le_sum fun y hy ↦ mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left (hle y hy) hc_neg.le))
        ENNReal.toReal_nonneg
    exact mul_le_mul_of_nonpos_left (Real.log_le_log (hpos g₂) hsum) hd_neg.le
  · have hc_pos : 0 < (r - 1) / r := div_pos (sub_pos.2 hgt) hr₀
    have hd_pos : 0 < r / (r - 1) := div_pos hr₀ (sub_pos.2 hgt)
    have hsum : (∑ y ∈ suppFinset Q, (Q y).toReal * Real.exp (((r - 1) / r) * g₁ y)) ≤
        ∑ y ∈ suppFinset Q, (Q y).toReal * Real.exp (((r - 1) / r) * g₂ y) :=
      Finset.sum_le_sum fun y hy ↦ mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hle y hy) hc_pos.le))
        ENNReal.toReal_nonneg
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (hpos g₁) hsum) hd_pos.le

/-- **Theorem 1, Equation (6) (`\label{eq:GainSibson}`, attainment)**: for all extended orders
$\alpha \in [0, \infty]$, `optimalSoftDecision` attains `channelSibsonMutualInfo`. -/
theorem jointFTildeInfoGain_optimalSoftDecision [Fintype X] [Fintype Y] (α : ℝ≥0∞) (P_X : PMF X)
    (W : DiscreteChannel X Y) :
    jointFTildeInfoGain α (optimalSoftDecision α P_X W) P_X W =
      channelSibsonMutualInfo α P_X W := by
  by_cases h0 : α = 0
  · subst h0
    simp only [jointFTildeInfoGain_zero, channelSibsonMutualInfo_zero_eq_inf_posterior,
      fTildeInfoGain_optimalSoftDecision_eq_pmfRenyiDiv]
  by_cases h1 : α = 1
  · subst h1
    simp only [jointFTildeInfoGain_one, channelSibsonMutualInfo_one_eq_sum_posterior,
      fTildeInfoGain_optimalSoftDecision_eq_pmfRenyiDiv]
  by_cases htop : α = ∞
  · subst htop
    rw [jointFTildeInfoGain_top, channelSibsonMutualInfo_top_eq_log_sum_posterior,
      joint_sum_eq_sum_output_posterior P_X W
        (fun x y ↦ (optimalSoftDecision ∞ P_X W y x).toReal / (P_X x).toReal)]
    congr 1
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    congr 1
    obtain ⟨x₀, hx₀, hΦ₀⟩ := exists_mem_suppFinset_optimalTiltedPMF_ne_zero ∞
      (posteriorPMF P_X W y) P_X (posteriorPMF_support_subset P_X W y)
    have hSy_pos : 0 < ∑ x ∈ suppFinset (posteriorPMF P_X W y),
        (posteriorPMF P_X W y x).toReal *
          ((optimalSoftDecision ∞ P_X W y x).toReal / (P_X x).toReal) :=
      (mul_pos (toReal_pos_of_mem_suppFinset hx₀)
        (div_pos (ENNReal.toReal_pos hΦ₀ ((optimalSoftDecision ∞ P_X W y).apply_ne_top x₀))
          (toReal_pos_of_support_subset (posteriorPMF_support_subset P_X W y) hx₀))).trans_le
        (Finset.single_le_sum (fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg
          (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)) hx₀)
    rw [← fTildeInfoGain_optimalSoftDecision_eq_pmfRenyiDiv ∞ P_X W y, fTildeInfoGain_top,
      Real.exp_log hSy_pos]
  · set r : ℝ := α.toReal
    have hr₀ : 0 < r := ENNReal.toReal_pos h0 htop
    have hr₁ : r ≠ 1 := fun h ↦ h1 ((ENNReal.toReal_eq_one_iff α).1 h)
    have hα_eq : α = ENNReal.ofReal r := (ENNReal.ofReal_toReal htop).symm
    rw [hα_eq, jointFTildeInfoGain_ofReal_eq_fTildeMean hr₀ hr₁,
      channelSibsonMutualInfo_ofReal_eq_fTildeMean_posterior hr₀ hr₁]
    · simp only [fTildeInfoGain_optimalSoftDecision_eq_pmfRenyiDiv]
    · intro y _
      rw [support_optimalSoftDecision ENNReal.ofReal_ne_top]

/-- At $\alpha = \infty$, `jointFTildeInfoGain ∞ P_XHat_given_Y P_X W ≤ channelSibsonMutualInfo ∞`
holds for **all** soft decisions `P_XHat_given_Y : DiscreteChannel Y X` with no support constraint.
-/
theorem jointFTildeInfoGain_top_le_channelSibsonMutualInfo [Fintype X] [Fintype Y]
    (P_XHat_given_Y : DiscreteChannel Y X) (P_X : PMF X) (W : DiscreteChannel X Y) :
    jointFTildeInfoGain ∞ P_XHat_given_Y P_X W ≤ channelSibsonMutualInfo ∞ P_X W := by
  rw [jointFTildeInfoGain_top, channelSibsonMutualInfo_top_eq_log_sum_posterior,
    joint_sum_eq_sum_output_posterior P_X W
      (fun x y ↦ (P_XHat_given_Y y x).toReal / (P_X x).toReal)]
  set L : ℝ := ∑ y ∈ suppFinset (channelOutputPMF P_X W), (channelOutputPMF P_X W y).toReal *
    ∑ x ∈ suppFinset (posteriorPMF P_X W y),
      (posteriorPMF P_X W y x).toReal * ((P_XHat_given_Y y x).toReal / (P_X x).toReal)
  set R : ℝ := ∑ y ∈ suppFinset (channelOutputPMF P_X W),
    (channelOutputPMF P_X W y).toReal * Real.exp (pmfRenyiDiv ∞ (posteriorPMF P_X W y) P_X)
  have hL_nn : 0 ≤ L := Finset.sum_nonneg fun y _ ↦ mul_nonneg ENNReal.toReal_nonneg
    (Finset.sum_nonneg fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg
      (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))
  have hR_ge1 : 1 ≤ R := by
    calc
      (1 : ℝ) = ∑ y ∈ suppFinset (channelOutputPMF P_X W), (channelOutputPMF P_X W y).toReal :=
        (sum_suppFinset_toReal _).symm
      _ ≤ R := Finset.sum_le_sum fun y _ ↦ by
        have hnn : 0 ≤ pmfRenyiDiv ∞ (posteriorPMF P_X W y) P_X :=
          pmfRenyiDiv_nonneg ∞ _ _ (posteriorPMF_support_subset P_X W y)
        simpa using mul_le_mul_of_nonneg_left (Real.one_le_exp hnn) ENNReal.toReal_nonneg
  rcases eq_or_lt_of_le hL_nn with hL0 | hL_pos
  · rw [← hL0, Real.log_zero]
    exact Real.log_nonneg hR_ge1
  · refine Real.log_le_log hL_pos (Finset.sum_le_sum fun y _ ↦
      mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg)
    set S_y : ℝ := ∑ x ∈ suppFinset (posteriorPMF P_X W y),
      (posteriorPMF P_X W y x).toReal * ((P_XHat_given_Y y x).toReal / (P_X x).toReal)
    have hSy_nn : 0 ≤ S_y := Finset.sum_nonneg fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg
      (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    rcases eq_or_lt_of_le hSy_nn with hSy0 | hSy_pos
    · rw [← hSy0]; exact (Real.exp_pos _).le
    · rw [← Real.exp_log hSy_pos, ← fTildeInfoGain_top]
      exact Real.exp_le_exp.2 (fTildeInfoGain_top_le_pmfRenyiDiv_top
        (P_XHat_given_Y y) P_X (posteriorPMF P_X W y) (posteriorPMF_support_subset P_X W y))

private lemma jointFTildeInfoGain_ofReal_le_of_one_lt [Fintype X] [Fintype Y] {r : ℝ}
    (hr₁ : 1 < r) (P_XHat_given_Y : DiscreteChannel Y X) (P_X : PMF X) (W : DiscreteChannel X Y)
    (hinter : ∃ xy ∈ suppFinset (channelJointPMF P_X W), P_XHat_given_Y xy.2 xy.1 ≠ 0) :
    jointFTildeInfoGain (ENNReal.ofReal r) P_XHat_given_Y P_X W ≤
      channelSibsonMutualInfo (ENNReal.ofReal r) P_X W := by
  have hr₀ : 0 < r := zero_lt_one.trans hr₁
  have hr_ne1 : r ≠ 1 := hr₁.ne'
  rw [jointFTildeInfoGain_ofReal hr₀ hr_ne1,
    channelSibsonMutualInfo_ofReal_eq_fTildeMean_posterior hr₀ hr_ne1]
  have hL_pos : 0 < ∑ xy ∈ suppFinset (channelJointPMF P_X W),
      (channelJointPMF P_X W xy).toReal *
        ((P_XHat_given_Y xy.2 xy.1).toReal / (P_X xy.1).toReal) ^ ((r - 1) / r) := by
    obtain ⟨xy₀, hxy₀, hΦ₀⟩ := hinter
    have hPx_ne : P_X xy₀.1 ≠ 0 := (mem_suppFinset_channelJointPMF_iff.1 hxy₀).1
    exact (mul_pos (toReal_pos_of_mem_suppFinset hxy₀)
      (Real.rpow_pos_of_pos
        (div_pos (ENNReal.toReal_pos hΦ₀ ((P_XHat_given_Y xy₀.2).apply_ne_top _))
          (ENNReal.toReal_pos hPx_ne (P_X.apply_ne_top _))) ((r - 1) / r))).trans_le
      (Finset.single_le_sum (f := fun xy ↦ (channelJointPMF P_X W xy).toReal *
        ((P_XHat_given_Y xy.2 xy.1).toReal / (P_X xy.1).toReal) ^ ((r - 1) / r))
        (fun xy _ ↦ mul_nonneg ENNReal.toReal_nonneg
          (Real.rpow_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) _)) hxy₀)
  refine mul_le_mul_of_nonneg_left (Real.log_le_log hL_pos ?_)
    (div_nonneg hr₀.le (sub_pos.2 hr₁).le)
  rw [joint_sum_eq_sum_output_posterior P_X W
    (fun x y ↦ ((P_XHat_given_Y y x).toReal / (P_X x).toReal) ^ ((r - 1) / r))]
  refine Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  set S_y : ℝ := ∑ x ∈ suppFinset (posteriorPMF P_X W y),
    (posteriorPMF P_X W y x).toReal * ((P_XHat_given_Y y x).toReal / (P_X x).toReal) ^ ((r - 1) / r)
  by_cases hy_inter : ∃ x ∈ suppFinset (posteriorPMF P_X W y), P_XHat_given_Y y x ≠ 0
  · obtain ⟨x₀, hx₀, hΦ₀⟩ := hy_inter
    have hSy_pos : 0 < S_y :=
      (mul_pos (toReal_pos_of_mem_suppFinset hx₀)
        (Real.rpow_pos_of_pos
          (div_pos (ENNReal.toReal_pos hΦ₀ ((P_XHat_given_Y y).apply_ne_top x₀))
            (toReal_pos_of_support_subset (posteriorPMF_support_subset P_X W y) hx₀))
          ((r - 1) / r))).trans_le
        (Finset.single_le_sum (f := fun x ↦ (posteriorPMF P_X W y x).toReal *
          ((P_XHat_given_Y y x).toReal / (P_X x).toReal) ^ ((r - 1) / r))
          (fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg
            (Real.rpow_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) _)) hx₀)
    have hle := fTildeInfoGainEReal_le_pmfRenyiDiv (ENNReal.ofReal r) (P_XHat_given_Y y) P_X
      (posteriorPMF P_X W y) (posteriorPMF_support_subset P_X W y)
    have h1_lt : ¬ ENNReal.ofReal r ≤ 1 := by
      rw [not_le]
      exact (ENNReal.ofReal_one ▸ (ENNReal.ofReal_lt_ofReal_iff hr₀).2 hr₁)
    rw [fTildeInfoGainEReal_def, ite_eq_right h1_lt, ite_eq_left ⟨x₀, hx₀, hΦ₀⟩,
      EReal.coe_le_coe_iff] at hle
    have hexp_eq : S_y = Real.exp (((r - 1) / r) *
        fTildeInfoGain (ENNReal.ofReal r) (P_XHat_given_Y y) P_X (posteriorPMF P_X W y)) := by
      rw [fTildeInfoGain_ofReal hr₀ hr_ne1]
      have hcancel : (r - 1) / r * (r / (r - 1) * Real.log S_y) = Real.log S_y := by
        field_simp [hr₀.ne', sub_ne_zero.2 hr_ne1]
      rw [hcancel, Real.exp_log hSy_pos]
    rw [hexp_eq]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hle (div_nonneg (sub_pos.2 hr₁).le hr₀.le))
  · push Not at hy_inter
    have hSy0 : S_y = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hexp_ne : (r - 1) / r ≠ 0 := (div_pos (sub_pos.2 hr₁) hr₀).ne'
      simp [hy_inter x hx, Real.zero_rpow hexp_ne]
    rw [hSy0]
    exact (Real.exp_pos _).le

/-- **Theorem 1, Equation (6) (`\label{eq:GainSibson}`, upper bound in `ℝ`)**: for all
$\alpha \in [0, \infty]$ and any soft decision $\mathbf{P}_{\hat{X}|Y}$ satisfying
$\mathbf{P}_{X|Y=y} \ll \mathbf{P}_{\hat{X}|Y=y}$ on $\mathrm{supp}(P_Y)$. -/
theorem jointFTildeInfoGain_le_channelSibsonMutualInfo [Fintype X] [Fintype Y] (α : ℝ≥0∞)
    (P_XHat_given_Y : DiscreteChannel Y X) (P_X : PMF X) (W : DiscreteChannel X Y)
    (hsupp : ∀ y ∈ suppFinset (channelOutputPMF P_X W),
      (posteriorPMF P_X W y).support ⊆ (P_XHat_given_Y y).support) :
    jointFTildeInfoGain α P_XHat_given_Y P_X W ≤ channelSibsonMutualInfo α P_X W := by
  have hpt : ∀ y ∈ suppFinset (channelOutputPMF P_X W),
      fTildeInfoGain α (P_XHat_given_Y y) P_X (posteriorPMF P_X W y) ≤
        pmfRenyiDiv α (posteriorPMF P_X W y) P_X := fun y hy ↦
    fTildeInfoGain_le_pmfRenyiDiv α (P_XHat_given_Y y) P_X (posteriorPMF P_X W y)
      (posteriorPMF_support_subset P_X W y) (hsupp y hy)
  by_cases h0 : α = 0
  · subst h0
    rw [jointFTildeInfoGain_zero, channelSibsonMutualInfo_zero_eq_inf_posterior]
    exact Finset.le_inf' _ _ fun y hy ↦ (Finset.inf'_le _ hy).trans (hpt y hy)
  by_cases h1 : α = 1
  · subst h1
    rw [jointFTildeInfoGain_one, channelSibsonMutualInfo_one_eq_sum_posterior]
    exact Finset.sum_le_sum fun y hy ↦ mul_le_mul_of_nonneg_left (hpt y hy) ENNReal.toReal_nonneg
  by_cases htop : α = ∞
  · subst htop
    exact jointFTildeInfoGain_top_le_channelSibsonMutualInfo P_XHat_given_Y P_X W
  · set r : ℝ := α.toReal
    have hr₀ : 0 < r := ENNReal.toReal_pos h0 htop
    have hr₁ : r ≠ 1 := fun h ↦ h1 ((ENNReal.toReal_eq_one_iff α).1 h)
    have hα_eq : α = ENNReal.ofReal r := (ENNReal.ofReal_toReal htop).symm
    rw [hα_eq] at hpt ⊢
    rw [jointFTildeInfoGain_ofReal_eq_fTildeMean hr₀ hr₁ P_XHat_given_Y P_X W hsupp,
      channelSibsonMutualInfo_ofReal_eq_fTildeMean_posterior hr₀ hr₁ P_X W]
    exact fTildeMean_suppFinset_mono hr₀ hr₁ (channelOutputPMF P_X W) hpt

/-- **Theorem 1, Equation (6) (`\label{eq:GainSibson}`, `IsGreatest` form in `ℝ`)**. -/
theorem isGreatest_jointFTildeInfoGain [Fintype X] [Fintype Y] {α : ℝ≥0∞} (hαtop : α ≠ ∞)
    (P_X : PMF X) (W : DiscreteChannel X Y) :
    IsGreatest ((fun P_XHat_given_Y : DiscreteChannel Y X ↦
      jointFTildeInfoGain α P_XHat_given_Y P_X W) ''
        {P_XHat_given_Y : DiscreteChannel Y X | ∀ y ∈ suppFinset (channelOutputPMF P_X W),
          (posteriorPMF P_X W y).support ⊆ (P_XHat_given_Y y).support})
      (channelSibsonMutualInfo α P_X W) := by
  refine ⟨⟨optimalSoftDecision α P_X W, ?_,
    jointFTildeInfoGain_optimalSoftDecision α P_X W⟩, ?_⟩
  · intro y _
    rw [support_optimalSoftDecision hαtop]
  · rintro _ ⟨P_XHat_given_Y, hsupp, rfl⟩
    exact jointFTildeInfoGain_le_channelSibsonMutualInfo α P_XHat_given_Y P_X W hsupp

/-- **Theorem 1, Equation (6) (`\label{eq:GainSibson}`, `sSup` form in `ℝ`)**. -/
theorem csSup_jointFTildeInfoGain_eq_channelSibsonMutualInfo [Fintype X] [Fintype Y] {α : ℝ≥0∞}
    (hαtop : α ≠ ∞) (P_X : PMF X) (W : DiscreteChannel X Y) :
    sSup ((fun P_XHat_given_Y : DiscreteChannel Y X ↦
      jointFTildeInfoGain α P_XHat_given_Y P_X W) ''
        {P_XHat_given_Y : DiscreteChannel Y X | ∀ y ∈ suppFinset (channelOutputPMF P_X W),
          (posteriorPMF P_X W y).support ⊆ (P_XHat_given_Y y).support}) =
      channelSibsonMutualInfo α P_X W :=
  (isGreatest_jointFTildeInfoGain hαtop P_X W).csSup_eq

/-- **Theorem 1, Equation (6) at $\alpha = \infty$ (`IsGreatest` form in `ℝ` over all channels)**.
-/
theorem isGreatest_jointFTildeInfoGain_top [Fintype X] [Fintype Y] (P_X : PMF X)
    (W : DiscreteChannel X Y) :
    IsGreatest (Set.range fun P_XHat_given_Y : DiscreteChannel Y X ↦
        jointFTildeInfoGain ∞ P_XHat_given_Y P_X W)
      (channelSibsonMutualInfo ∞ P_X W) := by
  refine ⟨⟨optimalSoftDecision ∞ P_X W, jointFTildeInfoGain_optimalSoftDecision ∞ P_X W⟩, ?_⟩
  rintro _ ⟨P_XHat_given_Y, rfl⟩
  exact jointFTildeInfoGain_top_le_channelSibsonMutualInfo P_XHat_given_Y P_X W

/-- **Theorem 1, Equation (6) at $\alpha = \infty$ (`⨆` form in `ℝ` over all channels)**. -/
theorem iSup_jointFTildeInfoGain_top_eq_channelSibsonMutualInfo [Fintype X] [Fintype Y]
    (P_X : PMF X) (W : DiscreteChannel X Y) :
    (⨆ P_XHat_given_Y : DiscreteChannel Y X, jointFTildeInfoGain ∞ P_XHat_given_Y P_X W) =
      channelSibsonMutualInfo ∞ P_X W :=
  (isGreatest_jointFTildeInfoGain_top P_X W).csSup_eq

/-- **Theorem 1, Equation (6) (`\label{eq:GainSibson}`, unrestricted `IsGreatest` in `EReal`)**:
for **all** $\alpha \in [0, \infty]$, `channelSibsonMutualInfo α P_X W` is the maximum of
`jointFTildeInfoGainEReal` over **all** soft decisions `DiscreteChannel Y X`. -/
theorem isGreatest_jointFTildeInfoGainEReal [Fintype X] [Fintype Y] (α : ℝ≥0∞) (P_X : PMF X)
    (W : DiscreteChannel X Y) :
    IsGreatest (Set.range fun P_XHat_given_Y : DiscreteChannel Y X ↦
        jointFTildeInfoGainEReal α P_XHat_given_Y P_X W)
      (channelSibsonMutualInfo α P_X W : EReal) := by
  refine ⟨⟨optimalSoftDecision α P_X W, ?_⟩, ?_⟩
  · dsimp only
    rw [jointFTildeInfoGainEReal_def]
    by_cases h1 : α ≤ 1
    · have htop : α ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top h1
      have hsupp : ∀ y ∈ suppFinset (channelOutputPMF P_X W),
          (posteriorPMF P_X W y).support ⊆ (optimalSoftDecision α P_X W y).support := fun y _ ↦
        (support_optimalSoftDecision htop P_X W y).ge
      rw [ite_eq_left h1, ite_eq_left hsupp, jointFTildeInfoGain_optimalSoftDecision]
    · obtain ⟨y₀, hy₀⟩ := suppFinset_nonempty (channelOutputPMF P_X W)
      obtain ⟨x₀, hx₀, hΦ₀⟩ := exists_mem_suppFinset_optimalTiltedPMF_ne_zero α
        (posteriorPMF P_X W y₀) P_X (posteriorPMF_support_subset P_X W y₀)
      have hxy₀ : (x₀, y₀) ∈ suppFinset (channelJointPMF P_X W) := by
        rw [mem_suppFinset_channelJointPMF_iff]
        have hpost := (mem_suppFinset_posteriorPMF_iff (mem_suppFinset_iff.1 hy₀)).1 hx₀
        exact ⟨hpost.2, hpost.1⟩
      rw [ite_eq_right h1, ite_eq_left ⟨(x₀, y₀), hxy₀, hΦ₀⟩,
        jointFTildeInfoGain_optimalSoftDecision]
  · rintro _ ⟨P_XHat_given_Y, rfl⟩
    dsimp only
    rw [jointFTildeInfoGainEReal_def]
    by_cases h1 : α ≤ 1
    · rw [ite_eq_left h1]
      by_cases hsupp : ∀ y ∈ suppFinset (channelOutputPMF P_X W),
          (posteriorPMF P_X W y).support ⊆ (P_XHat_given_Y y).support
      · rw [ite_eq_left hsupp]
        exact EReal.coe_le_coe_iff.2
          (jointFTildeInfoGain_le_channelSibsonMutualInfo α P_XHat_given_Y P_X W hsupp)
      · rw [ite_eq_right hsupp]; exact bot_le
    · rw [ite_eq_right h1]
      by_cases hinter : ∃ xy ∈ suppFinset (channelJointPMF P_X W), P_XHat_given_Y xy.2 xy.1 ≠ 0
      · rw [ite_eq_left hinter]
        push Not at h1
        by_cases htop : α = ∞
        · subst htop
          exact EReal.coe_le_coe_iff.2
            (jointFTildeInfoGain_top_le_channelSibsonMutualInfo P_XHat_given_Y P_X W)
        · have hgt : 1 < α.toReal := by
            have h1' : (1 : ℝ≥0∞).toReal < α.toReal :=
              (ENNReal.toReal_lt_toReal ENNReal.one_ne_top htop).2 h1
            simpa using h1'
          have hα_eq : α = ENNReal.ofReal α.toReal := (ENNReal.ofReal_toReal htop).symm
          rw [hα_eq]
          exact EReal.coe_le_coe_iff.2
            (jointFTildeInfoGain_ofReal_le_of_one_lt hgt P_XHat_given_Y P_X W hinter)
      · rw [ite_eq_right hinter]; exact bot_le

/-- **Theorem 1, Equation (6) (`\label{eq:GainSibson}`, unrestricted `⨆` in `EReal`)**. -/
theorem iSup_jointFTildeInfoGainEReal_eq_channelSibsonMutualInfo [Fintype X] [Fintype Y]
    (α : ℝ≥0∞) (P_X : PMF X) (W : DiscreteChannel X Y) :
    (⨆ P_XHat_given_Y : DiscreteChannel Y X, jointFTildeInfoGainEReal α P_XHat_given_Y P_X W) =
      (channelSibsonMutualInfo α P_X W : EReal) :=
  (isGreatest_jointFTildeInfoGainEReal α P_X W).csSup_eq

end Theorem1Leakage

end Papers.arxiv_2405_00423
