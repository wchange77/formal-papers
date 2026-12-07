module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zachary Robertson, "Mutual Evaluation and Supervision without Peers", arXiv:2609.20789 (v1),
https://arxiv.org/abs/2609.20789v1. Original paper copyright (c) 2026 Zachary Robertson, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.KullbackLeibler.ChiSqMoments

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Probability.ProbabilityMassFunction.Monad

/-!
# Pearson and Shannon Mutual Information and Data Processing Inequalities

This module formalizes finite Pearson $\chi^2$ mutual information $I_{\chi^2}(X; Z)$, Shannon mutual
information $I(X; Z)$, their bridges to Mathlib's `InformationTheory.chiSqDiv` and
`InformationTheory.mutualInfo`, nonnegativity and product-law vanishing, general $f$-divergence data
processing inequalities under stochastic and deterministic post-processing, and the Section 1
conditional-independence data processing inequality $I(Y_1; Y_2) \le I(X; Y_1)$ (and its Pearson
counterpart) from Zachary Robertson, *Mutual Evaluation and Supervision without Peers*
(`arXiv:2609.20789v1`).

## Main declarations

* `Papers.arxiv_2609_20789.pearsonMutualInfo`, `Papers.arxiv_2609_20789.shannonMutualInfo`:
  Pearson $\chi^2$ and Shannon mutual information on finite joint probability mass functions.
* `Papers.arxiv_2609_20789.pearsonMutualInfo_eq_sum_pos`,
  `Papers.arxiv_2609_20789.shannonMutualInfo_eq_sum_pos`: support-restricted sum
  representations omitting zero-denominator and zero-mass terms.
* `Papers.arxiv_2609_20789.toReal_chiSqDiv_eq_pearsonMutualInfo`,
  `Papers.arxiv_2609_20789.toReal_mutualInfo_eq_shannonMutualInfo`: exact bridges to
  `InformationTheory.chiSqDiv` and `InformationTheory.mutualInfo`.
* `Papers.arxiv_2609_20789.pearsonMutualInfo_nonneg`,
  `Papers.arxiv_2609_20789.shannonMutualInfo_nonneg`,
  `Papers.arxiv_2609_20789.pearsonMutualInfo_eq_zero_iff`,
  `Papers.arxiv_2609_20789.shannonMutualInfo_eq_zero_iff`: nonnegativity and product-law
  vanishing.
* `Papers.arxiv_2609_20789.postProcessSnd`,
  `Papers.arxiv_2609_20789.shannonMutualInfo_postProcessSnd_le`,
  `Papers.arxiv_2609_20789.pearsonMutualInfo_postProcessSnd_le`,
  `Papers.arxiv_2609_20789.shannonMutualInfo_map_snd_le`,
  `Papers.arxiv_2609_20789.pearsonMutualInfo_map_snd_le`: data processing inequalities under
  stochastic and deterministic post-processing.
* `Papers.arxiv_2609_20789.jointTaskReturn`, `Papers.arxiv_2609_20789.jointPeerReturns`,
  `Papers.arxiv_2609_20789.condIndep_shannonMutualInfo_le`,
  `Papers.arxiv_2609_20789.condIndep_pearsonMutualInfo_le`: Section 1 conditional-independence
  data processing inequality $I(Y_1; Y_2) \le I(X; Y_1)$.

## Source correspondence

* Section 1 (`\label{sec:introduction}`, `sections/introduction.tex` lines 26–30):
  `jointTaskReturn`, `jointPeerReturns`, `condIndep_shannonMutualInfo_le`,
  `condIndep_pearsonMutualInfo_le`.
* Section 3 (`\label{sec:annotations}`, `sections/annotations.tex` lines 7–23):
  `pearsonMutualInfo`, `shannonMutualInfo`, `pearsonMutualInfo_eq_sum_pos`,
  `shannonMutualInfo_eq_sum_pos`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_20789

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Real

section MutualInformationDefs

variable {α β γ : Type*}

/-- Pearson $\chi^2$ mutual information $I_{\chi^2}(X; Z) =
\sum_{x, z} \frac{p_{X,Z}(x,z)^2}{P(x) p_Z(z)} - 1$ for a finite joint PMF `p`. -/
noncomputable def pearsonMutualInfo [Fintype α] [Fintype β] (p : PMF (α × β)) : ℝ :=
  (∑ x : α, ∑ z : β,
    (p (x, z)).toReal ^ 2 / ((p.map Prod.fst x).toReal * (p.map Prod.snd z).toReal)) - 1

/-- Definitional unfolding of `pearsonMutualInfo`. -/
theorem pearsonMutualInfo_def [Fintype α] [Fintype β] (p : PMF (α × β)) :
    pearsonMutualInfo p =
      (∑ x : α, ∑ z : β,
        (p (x, z)).toReal ^ 2 / ((p.map Prod.fst x).toReal * (p.map Prod.snd z).toReal)) - 1 :=
  rfl

/-- Shannon mutual information $I(X; Z) =
\sum_{x, z} p_{X,Z}(x,z) \log \frac{p_{X,Z}(x,z)}{P(x) p_Z(z)}$ for a finite joint PMF `p`. -/
noncomputable def shannonMutualInfo [Fintype α] [Fintype β] (p : PMF (α × β)) : ℝ :=
  ∑ x : α, ∑ z : β,
    (p (x, z)).toReal *
      Real.log ((p (x, z)).toReal / ((p.map Prod.fst x).toReal * (p.map Prod.snd z).toReal))

/-- Definitional unfolding of `shannonMutualInfo`. -/
theorem shannonMutualInfo_def [Fintype α] [Fintype β] (p : PMF (α × β)) :
    shannonMutualInfo p =
      ∑ x : α, ∑ z : β,
        (p (x, z)).toReal *
          Real.log ((p (x, z)).toReal / ((p.map Prod.fst x).toReal * (p.map Prod.snd z).toReal)) :=
  rfl

/-- Sum of real probabilities over a finite PMF equals `1`. -/
theorem pmf_toReal_sum_univ [Fintype α] (q : PMF α) :
    ∑ x : α, (q x).toReal = 1 := by
  rw [← ENNReal.toReal_sum (fun x _ ↦ q.apply_ne_top x),
    ← tsum_fintype (L := SummationFilter.unconditional _), q.tsum_coe, ENNReal.toReal_one]

/-- First-marginal real probability as a row sum. -/
theorem fst_toReal_eq_sum [Finite α] [Fintype β] (p : PMF (α × β)) (x : α) :
    (p.map Prod.fst x).toReal = ∑ z : β, (p (x, z)).toReal := by
  classical
  let _ := Fintype.ofFinite α
  rw [PMF.map_apply, tsum_fintype (L := SummationFilter.unconditional _),
    ENNReal.toReal_sum, Fintype.sum_prod_type]
  · have hrow : ∀ a : α, (∑ b : β, (if x = a then p (a, b) else 0).toReal) =
        if x = a then ∑ b : β, (p (a, b)).toReal else 0 := fun a ↦ by
      split_ifs <;> simp
    simp_rw [hrow, Finset.sum_ite_eq, Finset.mem_univ]
    rfl
  · intro q _
    split_ifs
    · exact p.apply_ne_top q
    · exact ENNReal.zero_ne_top

/-- Second-marginal real probability as a column sum. -/
theorem snd_toReal_eq_sum [Fintype α] [Finite β] (p : PMF (α × β)) (z : β) :
    (p.map Prod.snd z).toReal = ∑ x : α, (p (x, z)).toReal := by
  classical
  let _ := Fintype.ofFinite β
  rw [PMF.map_apply, tsum_fintype (L := SummationFilter.unconditional _),
    ENNReal.toReal_sum, Fintype.sum_prod_type_right]
  · have hcol : ∀ b : β, (∑ a : α, (if z = b then p (a, b) else 0).toReal) =
        if z = b then ∑ a : α, (p (a, b)).toReal else 0 := fun b ↦ by
      split_ifs <;> simp
    simp_rw [hcol, Finset.sum_ite_eq, Finset.mem_univ]
    rfl
  · intro q _
    split_ifs
    · exact p.apply_ne_top q
    · exact ENNReal.zero_ne_top

/-- Joint mass is bounded above by the first marginal mass. -/
theorem apply_toReal_le_fst [Finite α] [Finite β] (p : PMF (α × β)) (x : α) (z : β) :
    (p (x, z)).toReal ≤ (p.map Prod.fst x).toReal := by
  let _ := Fintype.ofFinite β
  rw [fst_toReal_eq_sum]
  exact Finset.single_le_sum (f := fun b ↦ (p (x, b)).toReal)
    (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ z)

/-- Joint mass is bounded above by the second marginal mass. -/
theorem apply_toReal_le_snd [Finite α] [Finite β] (p : PMF (α × β)) (x : α) (z : β) :
    (p (x, z)).toReal ≤ (p.map Prod.snd z).toReal := by
  let _ := Fintype.ofFinite α
  rw [snd_toReal_eq_sum]
  exact Finset.single_le_sum (f := fun a ↦ (p (a, z)).toReal)
    (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ x)

/-- Vanishing first marginal forces zero joint probability. -/
theorem apply_toReal_eq_zero_of_fst [Finite α] [Finite β] {p : PMF (α × β)} {x : α}
    (hx : (p.map Prod.fst x).toReal = 0) (z : β) :
    (p (x, z)).toReal = 0 :=
  le_antisymm ((apply_toReal_le_fst p x z).trans_eq hx) ENNReal.toReal_nonneg

/-- Vanishing second marginal forces zero joint probability. -/
theorem apply_toReal_eq_zero_of_snd [Finite α] [Finite β] {p : PMF (α × β)} {z : β}
    (hz : (p.map Prod.snd z).toReal = 0) (x : α) :
    (p (x, z)).toReal = 0 :=
  le_antisymm ((apply_toReal_le_snd p x z).trans_eq hz) ENNReal.toReal_nonneg

/-- Positive-denominator representation of `pearsonMutualInfo`: zero-denominator terms vanish
and may be omitted from the sum. -/
theorem pearsonMutualInfo_eq_sum_pos [Fintype α] [Fintype β] (p : PMF (α × β)) :
    pearsonMutualInfo p =
      (∑ x : α, ∑ z : β,
        if 0 < (p.map Prod.fst x).toReal * (p.map Prod.snd z).toReal then
          (p (x, z)).toReal ^ 2 / ((p.map Prod.fst x).toReal * (p.map Prod.snd z).toReal)
        else 0) - 1 := by
  rw [pearsonMutualInfo_def]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
  split_ifs with hpos
  · rfl
  · have hzero : (p.map Prod.fst x).toReal * (p.map Prod.snd z).toReal = 0 :=
      le_antisymm (not_lt.mp hpos) (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    rw [hzero, div_zero]

/-- Positive-mass representation of `shannonMutualInfo`: zero-mass terms contribute zero and may be
omitted from the sum. -/
theorem shannonMutualInfo_eq_sum_pos [Fintype α] [Fintype β] (p : PMF (α × β)) :
    shannonMutualInfo p =
      ∑ x : α, ∑ z : β,
        if 0 < (p (x, z)).toReal then
          (p (x, z)).toReal *
            Real.log ((p (x, z)).toReal / ((p.map Prod.fst x).toReal * (p.map Prod.snd z).toReal))
        else 0 := by
  rw [shannonMutualInfo_def]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
  split_ifs with hpos
  · rfl
  · have hzero : (p (x, z)).toReal = 0 :=
      le_antisymm (not_lt.mp hpos) ENNReal.toReal_nonneg
    rw [hzero, zero_mul]

private noncomputable def pearsonSqTerm (p : PMF (α × β)) (x : α) (z : β) : ℝ :=
  if 0 < (p.map Prod.fst x).toReal ∧ 0 < (p.map Prod.snd z).toReal then
    ((p (x, z)).toReal - (p.map Prod.fst x).toReal * (p.map Prod.snd z).toReal) ^ 2 /
      ((p.map Prod.fst x).toReal * (p.map Prod.snd z).toReal)
  else 0

private lemma pearsonSqTerm_nonneg (p : PMF (α × β)) (x : α) (z : β) :
    0 ≤ pearsonSqTerm p x z := by
  dsimp only [pearsonSqTerm]
  split_ifs
  · exact div_nonneg (sq_nonneg _) (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  · exact le_rfl

/-- Centered squared-residual identity for `pearsonMutualInfo`. -/
theorem pearsonMutualInfo_eq_sum_sq_sub [Fintype α] [Fintype β] (p : PMF (α × β)) :
    pearsonMutualInfo p =
      ∑ x : α, ∑ z : β,
        if 0 < (p.map Prod.fst x).toReal ∧ 0 < (p.map Prod.snd z).toReal then
          ((p (x, z)).toReal - (p.map Prod.fst x).toReal * (p.map Prod.snd z).toReal) ^ 2 /
            ((p.map Prod.fst x).toReal * (p.map Prod.snd z).toReal)
        else 0 := by
  rw [pearsonMutualInfo_def]
  have hsum_p : (∑ x : α, ∑ z : β,
      if 0 < (p.map Prod.fst x).toReal ∧ 0 < (p.map Prod.snd z).toReal then
        (p (x, z)).toReal
      else 0) = 1 := by
    have hcongr : (∑ x : α, ∑ z : β,
        if 0 < (p.map Prod.fst x).toReal ∧ 0 < (p.map Prod.snd z).toReal then
          (p (x, z)).toReal
        else 0) = ∑ x : α, ∑ z : β, (p (x, z)).toReal := by
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
      split_ifs with hxz
      · rfl
      · rw [not_and_or] at hxz
        rcases hxz with hx | hz
        · have hx0 : (p.map Prod.fst x).toReal = 0 :=
            le_antisymm (not_lt.mp hx) ENNReal.toReal_nonneg
          exact (apply_toReal_eq_zero_of_fst hx0 z).symm
        · have hz0 : (p.map Prod.snd z).toReal = 0 :=
            le_antisymm (not_lt.mp hz) ENNReal.toReal_nonneg
          exact (apply_toReal_eq_zero_of_snd hz0 x).symm
    rw [hcongr, ← Fintype.sum_prod_type' (fun x z ↦ (p (x, z)).toReal)]
    exact pmf_toReal_sum_univ p
  have hsum_prod : (∑ x : α, ∑ z : β,
      if 0 < (p.map Prod.fst x).toReal ∧ 0 < (p.map Prod.snd z).toReal then
        (p.map Prod.fst x).toReal * (p.map Prod.snd z).toReal
      else 0) = 1 := by
    have hcongr : (∑ x : α, ∑ z : β,
        if 0 < (p.map Prod.fst x).toReal ∧ 0 < (p.map Prod.snd z).toReal then
          (p.map Prod.fst x).toReal * (p.map Prod.snd z).toReal
        else 0) =
        (∑ x : α, (p.map Prod.fst x).toReal) * (∑ z : β, (p.map Prod.snd z).toReal) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      split_ifs with hxz
      · rfl
      · rw [not_and_or] at hxz
        rcases hxz with hx | hz
        · have hx0 : (p.map Prod.fst x).toReal = 0 :=
            le_antisymm (not_lt.mp hx) ENNReal.toReal_nonneg
          rw [hx0, zero_mul]
        · have hz0 : (p.map Prod.snd z).toReal = 0 :=
            le_antisymm (not_lt.mp hz) ENNReal.toReal_nonneg
          rw [hz0, mul_zero]
    rw [hcongr, pmf_toReal_sum_univ, pmf_toReal_sum_univ, mul_one]
  have hrhs : (∑ x : α, ∑ z : β,
      if 0 < (p.map Prod.fst x).toReal ∧ 0 < (p.map Prod.snd z).toReal then
        ((p (x, z)).toReal - (p.map Prod.fst x).toReal * (p.map Prod.snd z).toReal) ^ 2 /
          ((p.map Prod.fst x).toReal * (p.map Prod.snd z).toReal)
      else 0) =
      (∑ x : α, ∑ z : β,
        (p (x, z)).toReal ^ 2 / ((p.map Prod.fst x).toReal * (p.map Prod.snd z).toReal)) -
      2 * (∑ x : α, ∑ z : β,
        if 0 < (p.map Prod.fst x).toReal ∧ 0 < (p.map Prod.snd z).toReal then
          (p (x, z)).toReal
        else 0) +
      (∑ x : α, ∑ z : β,
        if 0 < (p.map Prod.fst x).toReal ∧ 0 < (p.map Prod.snd z).toReal then
          (p.map Prod.fst x).toReal * (p.map Prod.snd z).toReal
        else 0) := by
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
    split_ifs with hxz
    · set a := (p (x, z)).toReal
      set b := (p.map Prod.fst x).toReal * (p.map Prod.snd z).toReal
      have hb : b ≠ 0 := (mul_pos hxz.1 hxz.2).ne'
      calc (a - b) ^ 2 / b
          = (a ^ 2 - 2 * a * b + b * b) / b := by ring
        _ = a ^ 2 / b - 2 * a * (b / b) + b * (b / b) := by ring
        _ = a ^ 2 / b - 2 * a + b := by rw [div_self hb, mul_one, mul_one]
    · rw [not_and_or] at hxz
      rcases hxz with hx | hz
      · have hx0 : (p.map Prod.fst x).toReal = 0 :=
          le_antisymm (not_lt.mp hx) ENNReal.toReal_nonneg
        rw [hx0, zero_mul, div_zero, mul_zero, sub_zero, add_zero]
      · have hz0 : (p.map Prod.snd z).toReal = 0 :=
          le_antisymm (not_lt.mp hz) ENNReal.toReal_nonneg
        rw [hz0, mul_zero, div_zero, mul_zero, sub_zero, add_zero]
  linarith

/-- Pearson $\chi^2$ mutual information is always nonnegative. -/
theorem pearsonMutualInfo_nonneg [Fintype α] [Fintype β] (p : PMF (α × β)) :
    0 ≤ pearsonMutualInfo p := by
  rw [pearsonMutualInfo_eq_sum_sq_sub]
  exact Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun z _ ↦ pearsonSqTerm_nonneg p x z

/-- Pearson $\chi^2$ mutual information vanishes if and only if `p` equals the product of its
marginals. -/
theorem pearsonMutualInfo_eq_zero_iff [Fintype α] [Fintype β] (p : PMF (α × β)) :
    pearsonMutualInfo p = 0 ↔ ∀ x z, p (x, z) = p.map Prod.fst x * p.map Prod.snd z := by
  rw [pearsonMutualInfo_eq_sum_sq_sub]
  change (∑ x : α, ∑ z : β, pearsonSqTerm p x z = 0) ↔ _
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun x _ ↦
    Finset.sum_nonneg fun z _ ↦ pearsonSqTerm_nonneg p x z)]
  simp_rw [Finset.sum_eq_zero_iff_of_nonneg (fun z _ ↦ pearsonSqTerm_nonneg p _ z)]
  constructor
  · intro h x z
    have hxz := h x (Finset.mem_univ x) z (Finset.mem_univ z)
    dsimp only [pearsonSqTerm] at hxz
    split_ifs at hxz with hp
    · rw [div_eq_zero_iff, sq_eq_zero_iff, sub_eq_zero,
        or_iff_left (mul_pos hp.1 hp.2).ne'] at hxz
      rw [← ENNReal.ofReal_toReal (p.apply_ne_top (x, z)), hxz,
        ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal ((p.map Prod.fst).apply_ne_top x),
        ENNReal.ofReal_toReal ((p.map Prod.snd).apply_ne_top z)]
    · rw [not_and_or] at hp
      rcases hp with hx | hz
      · have hx0 : (p.map Prod.fst x).toReal = 0 :=
          le_antisymm (not_lt.mp hx) ENNReal.toReal_nonneg
        have hpxz0 : (p (x, z)).toReal = 0 := apply_toReal_eq_zero_of_fst hx0 z
        have hx' : p.map Prod.fst x = 0 :=
          (ENNReal.toReal_eq_zero_iff _).mp hx0 |>.resolve_right ((p.map Prod.fst).apply_ne_top x)
        have hpxz' : p (x, z) = 0 :=
          (ENNReal.toReal_eq_zero_iff _).mp hpxz0 |>.resolve_right (p.apply_ne_top (x, z))
        simp [hx', hpxz']
      · have hz0 : (p.map Prod.snd z).toReal = 0 :=
          le_antisymm (not_lt.mp hz) ENNReal.toReal_nonneg
        have hpxz0 : (p (x, z)).toReal = 0 := apply_toReal_eq_zero_of_snd hz0 x
        have hz' : p.map Prod.snd z = 0 :=
          (ENNReal.toReal_eq_zero_iff _).mp hz0 |>.resolve_right ((p.map Prod.snd).apply_ne_top z)
        have hpxz' : p (x, z) = 0 :=
          (ENNReal.toReal_eq_zero_iff _).mp hpxz0 |>.resolve_right (p.apply_ne_top (x, z))
        simp [hz', hpxz']
  · intro h x _ z _
    dsimp only [pearsonSqTerm]
    split_ifs
    · have hreal : (p (x, z)).toReal = (p.map Prod.fst x).toReal * (p.map Prod.snd z).toReal := by
        rw [h x z, ENNReal.toReal_mul]
      simp [hreal]
    · rfl

/-- Bridge between `InformationTheory.chiSqDiv` and `pearsonMutualInfo` on finite product spaces. -/
theorem toReal_chiSqDiv_eq_pearsonMutualInfo
    [Fintype α] [Fintype β] [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β] (p : PMF (α × β)) :
    (InformationTheory.chiSqDiv p.toMeasure (p.toMeasure.fst.prod p.toMeasure.snd)).toReal =
      pearsonMutualInfo p := by
  classical
  set μ : Measure (α × β) := p.toMeasure
  set ν : Measure (α × β) := μ.fst.prod μ.snd
  have hfst : μ.fst = (p.map Prod.fst).toMeasure := by
    rw [Measure.fst, ← PMF.toMeasure_map _ _ measurable_fst]
  have hsnd : μ.snd = (p.map Prod.snd).toMeasure := by
    rw [Measure.snd, ← PMF.toMeasure_map _ _ measurable_snd]
  have hν : ν = (p.map Prod.fst).toMeasure.prod (p.map Prod.snd).toMeasure := by
    dsimp only [ν]
    rw [hfst, hsnd]
  have hν_sing : ∀ q : α × β, ν {q} = p.map Prod.fst q.1 * p.map Prod.snd q.2 := by
    rintro ⟨x, z⟩
    rw [hν, ← Set.singleton_prod_singleton, Measure.prod_prod,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x),
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton z)]
  have hac : μ ≪ ν := Measure.AbsolutelyContinuous.mk fun s _ hs ↦ by
    rw [← (Set.toFinite s).coe_toFinset, ← sum_measure_singleton]
    refine Finset.sum_eq_zero fun q hq ↦ ?_
    have hνq : ν {q} = 0 :=
      measure_mono_null (Set.singleton_subset_iff.2 ((Set.toFinite s).mem_toFinset.1 hq)) hs
    rw [hν_sing q, mul_eq_zero] at hνq
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton q)]
    rcases hνq with hf | hs'
    · have hf0 : (p.map Prod.fst q.1).toReal = 0 := by simp [hf]
      have hp0 := apply_toReal_eq_zero_of_fst hf0 q.2
      exact (ENNReal.toReal_eq_zero_iff _).mp hp0 |>.resolve_right (p.apply_ne_top q)
    · have hs0 : (p.map Prod.snd q.2).toReal = 0 := by simp [hs']
      have hp0 := apply_toReal_eq_zero_of_snd hs0 q.1
      exact (ENNReal.toReal_eq_zero_iff _).mp hp0 |>.resolve_right (p.apply_ne_top q)
  rw [InformationTheory.chiSqDiv_of_ac hac, lintegral_fintype]
  have hterm : ∀ q : α × β,
      ENNReal.ofReal (((μ.rnDeriv ν q).toReal - 1) ^ 2) * ν {q} =
        ENNReal.ofReal (pearsonSqTerm p q.1 q.2) := by
    intro ⟨x, z⟩
    dsimp only [pearsonSqTerm]
    split_ifs with hxz
    · have hνne : ν {(x, z)} ≠ 0 := by
        rw [hν_sing (x, z), mul_ne_zero_iff]
        exact ⟨fun h ↦ hxz.1.ne' (by simp [h]), fun h ↦ hxz.2.ne' (by simp [h])⟩
      have hrn : (μ.rnDeriv ν (x, z)).toReal =
          (p (x, z)).toReal / ((p.map Prod.fst x).toReal * (p.map Prod.snd z).toReal) := by
        rw [Measure.rnDeriv_eq_measure_singleton_div hνne (measure_ne_top ν _),
          ENNReal.toReal_div, hν_sing (x, z), ENNReal.toReal_mul,
          PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton (x, z))]
      rw [hrn, hν_sing (x, z),
        ← ENNReal.ofReal_toReal (ENNReal.mul_ne_top ((p.map Prod.fst).apply_ne_top x)
          ((p.map Prod.snd).apply_ne_top z)),
        ← ENNReal.ofReal_mul (sq_nonneg _), ENNReal.toReal_mul]
      congr 1
      set a := (p (x, z)).toReal
      set b := (p.map Prod.fst x).toReal * (p.map Prod.snd z).toReal
      have hb : b ≠ 0 := (mul_pos hxz.1 hxz.2).ne'
      change (a / b - 1) ^ 2 * b = (a - b) ^ 2 / b
      field_simp
    · rw [not_and_or] at hxz
      rcases hxz with hx | hz
      · have hx0 : (p.map Prod.fst x).toReal = 0 :=
          le_antisymm (not_lt.mp hx) ENNReal.toReal_nonneg
        have hx' : p.map Prod.fst x = 0 :=
          (ENNReal.toReal_eq_zero_iff _).mp hx0 |>.resolve_right ((p.map Prod.fst).apply_ne_top x)
        simp [hν_sing, hx']
      · have hz0 : (p.map Prod.snd z).toReal = 0 :=
          le_antisymm (not_lt.mp hz) ENNReal.toReal_nonneg
        have hz' : p.map Prod.snd z = 0 :=
          (ENNReal.toReal_eq_zero_iff _).mp hz0 |>.resolve_right ((p.map Prod.snd).apply_ne_top z)
        simp [hν_sing, hz']
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun q _ ↦ pearsonSqTerm_nonneg p q.1 q.2),
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun q _ ↦ pearsonSqTerm_nonneg p q.1 q.2),
    pearsonMutualInfo_eq_sum_sq_sub]
  exact Fintype.sum_prod_type' (fun x z ↦ pearsonSqTerm p x z)

/-- Bridge between `InformationTheory.mutualInfo` and `shannonMutualInfo` on finite product
spaces. -/
theorem toReal_mutualInfo_eq_shannonMutualInfo
    [Fintype α] [Fintype β] [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β] (p : PMF (α × β)) :
    (InformationTheory.mutualInfo p.toMeasure).toReal = shannonMutualInfo p := by
  classical
  rw [InformationTheory.toReal_mutualInfo_eq p.toMeasure, shannonMutualInfo_def]
  have hfst : p.toMeasure.fst = (p.map Prod.fst).toMeasure := by
    rw [Measure.fst, ← PMF.toMeasure_map _ _ measurable_fst]
  have hsnd : p.toMeasure.snd = (p.map Prod.snd).toMeasure := by
    rw [Measure.snd, ← PMF.toMeasure_map _ _ measurable_snd]
  rw [hfst, hsnd, InformationTheory.shannonEntropyReal_toMeasure,
    InformationTheory.shannonEntropyReal_toMeasure, InformationTheory.shannonEntropyReal_toMeasure,
    InformationTheory.pmfShannonEntropyReal_def, InformationTheory.pmfShannonEntropyReal_def,
    InformationTheory.pmfShannonEntropyReal_def,
    Fintype.sum_prod_type' (fun x z ↦ Real.negMulLog ((p (x, z)).toReal))]
  have h1 : (∑ x : α, Real.negMulLog ((p.map Prod.fst x).toReal)) =
      ∑ x : α, ∑ z : β, -(p (x, z)).toReal * Real.log ((p.map Prod.fst x).toReal) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Real.negMulLog, neg_mul, fst_toReal_eq_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun z _ ↦ by ring
  have h2 : (∑ z : β, Real.negMulLog ((p.map Prod.snd z).toReal)) =
      ∑ x : α, ∑ z : β, -(p (x, z)).toReal * Real.log ((p.map Prod.snd z).toReal) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [Real.negMulLog, neg_mul, snd_toReal_eq_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ by ring
  rw [h1, h2]
  simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
  by_cases hp : (p (x, z)).toReal = 0
  · simp [hp]
  · have hp_pos : 0 < (p (x, z)).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hp)
    have hx_pos : 0 < (p.map Prod.fst x).toReal :=
      lt_of_lt_of_le hp_pos (apply_toReal_le_fst p x z)
    have hz_pos : 0 < (p.map Prod.snd z).toReal :=
      lt_of_lt_of_le hp_pos (apply_toReal_le_snd p x z)
    rw [Real.negMulLog, Real.log_div hp (mul_pos hx_pos hz_pos).ne',
      Real.log_mul hx_pos.ne' hz_pos.ne']
    ring

/-- Shannon mutual information is always nonnegative. -/
theorem shannonMutualInfo_nonneg [Fintype α] [Fintype β] (p : PMF (α × β)) :
    0 ≤ shannonMutualInfo p := by
  let : MeasurableSpace α := ⊤
  let : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  let : MeasurableSpace β := ⊤
  let : MeasurableSingletonClass β := ⟨fun _ ↦ trivial⟩
  rw [← toReal_mutualInfo_eq_shannonMutualInfo]
  exact ENNReal.toReal_nonneg

/-- Shannon mutual information vanishes if and only if `p` equals the product of its marginals. -/
theorem shannonMutualInfo_eq_zero_iff [Fintype α] [Fintype β] (p : PMF (α × β)) :
    shannonMutualInfo p = 0 ↔ ∀ x z, p (x, z) = p.map Prod.fst x * p.map Prod.snd z := by
  let : MeasurableSpace α := ⊤
  let : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  let : MeasurableSpace β := ⊤
  let : MeasurableSingletonClass β := ⟨fun _ ↦ trivial⟩
  rw [← toReal_mutualInfo_eq_shannonMutualInfo, ENNReal.toReal_eq_zero_iff,
    or_iff_left (InformationTheory.mutualInfo_ne_top_of_fintype p.toMeasure),
    InformationTheory.mutualInfo_eq_zero_iff]
  have hfst : p.toMeasure.fst = (p.map Prod.fst).toMeasure := by
    rw [Measure.fst, ← PMF.toMeasure_map _ _ measurable_fst]
  have hsnd : p.toMeasure.snd = (p.map Prod.snd).toMeasure := by
    rw [Measure.snd, ← PMF.toMeasure_map _ _ measurable_snd]
  constructor
  · intro h x z
    have hsing := congr_arg (fun m : Measure (α × β) ↦ m {(x, z)}) h
    have hprod : (p.toMeasure.fst.prod p.toMeasure.snd) {(x, z)} =
        p.map Prod.fst x * p.map Prod.snd z := by
      rw [hfst, hsnd, ← Set.singleton_prod_singleton, Measure.prod_prod,
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x),
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton z)]
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton (x, z)), hprod] at hsing
    exact hsing
  · intro h
    refine Measure.ext_of_singleton fun ⟨x, z⟩ ↦ ?_
    have hprod : (p.toMeasure.fst.prod p.toMeasure.snd) {(x, z)} =
        p.map Prod.fst x * p.map Prod.snd z := by
      rw [hfst, hsnd, ← Set.singleton_prod_singleton, Measure.prod_prod,
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x),
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton z)]
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton (x, z)), hprod]
    exact h x z

/-- Symmetry of `shannonMutualInfo` under swapping the two coordinates. -/
theorem shannonMutualInfo_comm [Fintype α] [Fintype β] (p : PMF (α × β)) :
    shannonMutualInfo (p.map Prod.swap) = shannonMutualInfo p := by
  classical
  rw [shannonMutualInfo_def, shannonMutualInfo_def, Finset.sum_comm]
  have hfst : (p.map Prod.swap).map Prod.fst = p.map Prod.snd := by
    rw [PMF.map_comp]; rfl
  have hsnd : (p.map Prod.swap).map Prod.snd = p.map Prod.fst := by
    rw [PMF.map_comp]; rfl
  rw [hfst, hsnd]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
  have hswap : p.map Prod.swap (z, x) = p (x, z) := by
    rw [PMF.map_apply, tsum_eq_single (x, z)]
    · simp
    · rintro ⟨a, b⟩ hab
      split_ifs with hzx
      · exact absurd (Prod.ext (Prod.mk.inj hzx).2.symm (Prod.mk.inj hzx).1.symm) hab
      · rfl
  rw [hswap, mul_comm ((p.map Prod.snd z).toReal)]

/-- Symmetry of `pearsonMutualInfo` under swapping the two coordinates. -/
theorem pearsonMutualInfo_comm [Fintype α] [Fintype β] (p : PMF (α × β)) :
    pearsonMutualInfo (p.map Prod.swap) = pearsonMutualInfo p := by
  classical
  rw [pearsonMutualInfo_def, pearsonMutualInfo_def]
  congr 1
  rw [Finset.sum_comm]
  have hfst : (p.map Prod.swap).map Prod.fst = p.map Prod.snd := by
    rw [PMF.map_comp]; rfl
  have hsnd : (p.map Prod.swap).map Prod.snd = p.map Prod.fst := by
    rw [PMF.map_comp]; rfl
  rw [hfst, hsnd]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
  have hswap : p.map Prod.swap (z, x) = p (x, z) := by
    rw [PMF.map_apply, tsum_eq_single (x, z)]
    · simp
    · rintro ⟨a, b⟩ hab
      split_ifs with hzx
      · exact absurd (Prod.ext (Prod.mk.inj hzx).2.symm (Prod.mk.inj hzx).1.symm) hab
      · rfl
  rw [hswap, mul_comm ((p.map Prod.snd z).toReal)]

end MutualInformationDefs

section DataProcessing

variable {X Y₁ Y₂ α β γ : Type*}

/-- Post-processing the second coordinate of a joint PMF `p` through a stochastic kernel `κ`. -/
noncomputable def postProcessSnd (p : PMF (α × β)) (κ : β → PMF γ) : PMF (α × γ) :=
  PMF.bind p fun q ↦ PMF.map (fun z ↦ (q.1, z)) (κ q.2)

/-- Definitional unfolding of `postProcessSnd`. -/
theorem postProcessSnd_def (p : PMF (α × β)) (κ : β → PMF γ) :
    postProcessSnd p κ = PMF.bind p fun q ↦ PMF.map (fun z ↦ (q.1, z)) (κ q.2) :=
  rfl

private lemma postProcessSnd_fst (p : PMF (α × β)) (κ : β → PMF γ) :
    (postProcessSnd p κ).map Prod.fst = p.map Prod.fst := by
  classical
  rw [postProcessSnd_def, PMF.map_bind]
  ext x
  simp only [PMF.map_comp, Function.comp_def, PMF.bind_apply, PMF.map_apply]
  refine tsum_congr fun q ↦ ?_
  by_cases hxq : x = q.1
  · subst hxq
    simp only [ite_true, (κ q.2).tsum_coe, mul_one]
  · simp [hxq]

private lemma postProcessSnd_apply [Finite α] [Fintype β]
    (p : PMF (α × β)) (κ : β → PMF γ) (x : α) (z : γ) :
    (postProcessSnd p κ (x, z)).toReal = ∑ y : β, (p (x, y)).toReal * (κ y z).toReal := by
  classical
  let _ := Fintype.ofFinite α
  rw [postProcessSnd_def, PMF.bind_apply, tsum_fintype (L := SummationFilter.unconditional _),
    ENNReal.toReal_sum, Fintype.sum_prod_type]
  · have hrow : ∀ a : α,
        (∑ b : β, (p (a, b) * PMF.map (fun w ↦ (a, w)) (κ b) (x, z)).toReal) =
          if a = x then ∑ b : β, (p (x, b)).toReal * (κ b z).toReal else 0 := by
      intro a
      split_ifs with hax
      · subst hax
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [ENNReal.toReal_mul, PMF.map_apply, tsum_eq_single z]
        · simp
        · intro w hw
          split_ifs with h
          · exact absurd (Prod.mk.inj h).2.symm hw
          · rfl
      · refine Finset.sum_eq_zero fun b _ ↦ ?_
        have hne : ¬ x = a := fun h ↦ hax h.symm
        simp only [PMF.map_apply, Prod.mk.injEq, hne, false_and, ite_false, tsum_zero,
          mul_zero, ENNReal.toReal_zero]
    simp_rw [hrow, Finset.sum_ite_eq', Finset.mem_univ]
    rfl
  · intro q _
    exact ENNReal.mul_ne_top (p.apply_ne_top q) ((PMF.map _ (κ q.2)).apply_ne_top _)

private lemma postProcessSnd_snd [Finite α] [Fintype β] [Finite γ]
    (p : PMF (α × β)) (κ : β → PMF γ) (z : γ) :
    ((postProcessSnd p κ).map Prod.snd z).toReal =
      ∑ y : β, (p.map Prod.snd y).toReal * (κ y z).toReal := by
  let _ := Fintype.ofFinite α
  let _ := Fintype.ofFinite γ
  rw [snd_toReal_eq_sum]
  simp_rw [postProcessSnd_apply, snd_toReal_eq_sum, Finset.sum_mul]
  exact Finset.sum_comm

private lemma fDiv_postProcessSnd_le [Fintype α] [Fintype β] [Fintype γ]
    (f : ℝ → ℝ) (hf : ConvexOn ℝ (Set.Ici 0) f) (hf0 : f 0 = 0)
    (p : PMF (α × β)) (κ : β → PMF γ) :
    (∑ x : α, ∑ z : γ,
      ((postProcessSnd p κ).map Prod.fst x).toReal * ((postProcessSnd p κ).map Prod.snd z).toReal *
        f ((postProcessSnd p κ (x, z)).toReal /
          (((postProcessSnd p κ).map Prod.fst x).toReal *
            ((postProcessSnd p κ).map Prod.snd z).toReal))) ≤
    (∑ x : α, ∑ y : β,
      (p.map Prod.fst x).toReal * (p.map Prod.snd y).toReal *
        f ((p (x, y)).toReal / ((p.map Prod.fst x).toReal * (p.map Prod.snd y).toReal))) := by
  rw [postProcessSnd_fst]
  have hpoint : ∀ x : α, ∀ z : γ,
      (p.map Prod.fst x).toReal * ((postProcessSnd p κ).map Prod.snd z).toReal *
        f ((postProcessSnd p κ (x, z)).toReal /
          ((p.map Prod.fst x).toReal * ((postProcessSnd p κ).map Prod.snd z).toReal)) ≤
      ∑ y : β, (κ y z).toReal * ((p.map Prod.fst x).toReal * (p.map Prod.snd y).toReal *
        f ((p (x, y)).toReal / ((p.map Prod.fst x).toReal * (p.map Prod.snd y).toReal))) := by
    intro x z
    set pX := (p.map Prod.fst x).toReal
    set pZ := ((postProcessSnd p κ).map Prod.snd z).toReal
    by_cases hX0 : pX = 0
    · have hlhs : pX * pZ * f ((postProcessSnd p κ (x, z)).toReal / (pX * pZ)) = 0 := by
        rw [hX0]
        simp [hf0]
      have hrhs : ∑ y : β, (κ y z).toReal * (pX * (p.map Prod.snd y).toReal *
          f ((p (x, y)).toReal / (pX * (p.map Prod.snd y).toReal))) = 0 :=
        Finset.sum_eq_zero fun y _ ↦ by rw [hX0]; simp [hf0]
      rw [hlhs, hrhs]
    by_cases hZ0 : pZ = 0
    · have hZ0' : ∑ y : β, (p.map Prod.snd y).toReal * (κ y z).toReal = 0 := by
        simpa [pZ, postProcessSnd_snd] using hZ0
      have hy_zero : ∀ y ∈ (Finset.univ : Finset β),
          (p.map Prod.snd y).toReal * (κ y z).toReal = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦
          mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg).mp hZ0'
      have hlhs : pX * pZ * f ((postProcessSnd p κ (x, z)).toReal / (pX * pZ)) = 0 := by
        rw [hZ0]
        simp [hf0]
      have hrhs : ∑ y : β, (κ y z).toReal * (pX * (p.map Prod.snd y).toReal *
          f ((p (x, y)).toReal / (pX * (p.map Prod.snd y).toReal))) = 0 := by
        refine Finset.sum_eq_zero fun y hy ↦ ?_
        calc (κ y z).toReal * (pX * (p.map Prod.snd y).toReal *
              f ((p (x, y)).toReal / (pX * (p.map Prod.snd y).toReal)))
            = pX * ((p.map Prod.snd y).toReal * (κ y z).toReal) *
                f ((p (x, y)).toReal / (pX * (p.map Prod.snd y).toReal)) := by ring
          _ = 0 := by rw [hy_zero y hy, mul_zero, zero_mul]
      rw [hlhs, hrhs]
    have hX_pos : 0 < pX := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hX0)
    have hZ_pos : 0 < pZ := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hZ0)
    let w : β → ℝ := fun y ↦ (p.map Prod.snd y).toReal * (κ y z).toReal / pZ
    let a : β → ℝ := fun y ↦
      if (p.map Prod.snd y).toReal = 0 then 0
      else (p (x, y)).toReal / (pX * (p.map Prod.snd y).toReal)
    have hw_nonneg : ∀ y ∈ (Finset.univ : Finset β), 0 ≤ w y := fun y _ ↦
      div_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) hZ_pos.le
    have hw_sum : ∑ y ∈ (Finset.univ : Finset β), w y = 1 := by
      simp only [w, ← Finset.sum_div, ← postProcessSnd_snd, pZ, div_self hZ_pos.ne']
    have ha_mem : ∀ y ∈ (Finset.univ : Finset β), a y ∈ Set.Ici (0 : ℝ) := by
      intro y _
      dsimp only [a, Set.mem_Ici]
      split_ifs
      · exact le_rfl
      · exact div_nonneg ENNReal.toReal_nonneg (mul_nonneg hX_pos.le ENNReal.toReal_nonneg)
    have hcomb : ∑ y ∈ (Finset.univ : Finset β), w y * a y =
        (postProcessSnd p κ (x, z)).toReal / (pX * pZ) := by
      rw [postProcessSnd_apply, Finset.sum_div]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      dsimp only [w, a]
      split_ifs with hy0
      · rw [hy0, apply_toReal_eq_zero_of_snd hy0 x, zero_mul, zero_div, mul_zero, zero_div]
      · field_simp
    have hjensen := hf.map_sum_le hw_nonneg hw_sum ha_mem
    simp_rw [smul_eq_mul] at hjensen
    rw [hcomb] at hjensen
    have hscaled := mul_le_mul_of_nonneg_left hjensen (mul_pos hX_pos hZ_pos).le
    refine hscaled.trans_eq ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    dsimp only [w, a]
    split_ifs with hy0
    · rw [hy0, mul_zero, div_zero, hf0, mul_zero, mul_zero, mul_zero, mul_zero]
    · field_simp
  calc (∑ x : α, ∑ z : γ, (p.map Prod.fst x).toReal * ((postProcessSnd p κ).map Prod.snd z).toReal *
        f ((postProcessSnd p κ (x, z)).toReal /
          ((p.map Prod.fst x).toReal * ((postProcessSnd p κ).map Prod.snd z).toReal)))
      ≤ ∑ x : α, ∑ z : γ, ∑ y : β, (κ y z).toReal * ((p.map Prod.fst x).toReal *
          (p.map Prod.snd y).toReal *
          f ((p (x, y)).toReal / ((p.map Prod.fst x).toReal * (p.map Prod.snd y).toReal))) :=
        Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun z _ ↦ hpoint x z
    _ = ∑ x : α, ∑ y : β, (∑ z : γ, (κ y z).toReal) * ((p.map Prod.fst x).toReal *
          (p.map Prod.snd y).toReal *
          f ((p (x, y)).toReal / ((p.map Prod.fst x).toReal * (p.map Prod.snd y).toReal))) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [← Finset.sum_mul]
    _ = ∑ x : α, ∑ y : β, (p.map Prod.fst x).toReal * (p.map Prod.snd y).toReal *
          f ((p (x, y)).toReal / ((p.map Prod.fst x).toReal * (p.map Prod.snd y).toReal)) := by
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
        rw [pmf_toReal_sum_univ (κ y), one_mul]

private lemma sum_mul_log_div_eq [Fintype α] [Fintype β] (q : PMF (α × β)) :
    (∑ x : α, ∑ w : β, (q.map Prod.fst x).toReal * (q.map Prod.snd w).toReal *
      ((q (x, w)).toReal / ((q.map Prod.fst x).toReal * (q.map Prod.snd w).toReal) *
        Real.log ((q (x, w)).toReal /
          ((q.map Prod.fst x).toReal * (q.map Prod.snd w).toReal)))) =
      shannonMutualInfo q := by
  rw [shannonMutualInfo_def]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
  by_cases hxw : (q.map Prod.fst x).toReal * (q.map Prod.snd w).toReal = 0
  · rcases mul_eq_zero.mp hxw with hx | hw
    · rw [hx, apply_toReal_eq_zero_of_fst hx w]
      simp
    · rw [hw, apply_toReal_eq_zero_of_snd hw x]
      simp
  · rw [← mul_assoc, mul_div_cancel₀ _ hxw]

private lemma sum_mul_sq_div_eq [Fintype α] [Fintype β] (q : PMF (α × β)) :
    (∑ x : α, ∑ w : β, (q.map Prod.fst x).toReal * (q.map Prod.snd w).toReal *
      ((q (x, w)).toReal / ((q.map Prod.fst x).toReal * (q.map Prod.snd w).toReal)) ^ 2) =
      pearsonMutualInfo q + 1 := by
  rw [pearsonMutualInfo_def, sub_add_cancel]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
  by_cases hxw : (q.map Prod.fst x).toReal * (q.map Prod.snd w).toReal = 0
  · rcases mul_eq_zero.mp hxw with hx | hw
    · rw [hx, apply_toReal_eq_zero_of_fst hx w]
      simp
    · rw [hw, apply_toReal_eq_zero_of_snd hw x]
      simp
  · field_simp

/-- Data processing inequality for Shannon mutual information under stochastic post-processing. -/
theorem shannonMutualInfo_postProcessSnd_le [Fintype α] [Fintype β] [Fintype γ]
    (p : PMF (α × β)) (κ : β → PMF γ) :
    shannonMutualInfo (postProcessSnd p κ) ≤ shannonMutualInfo p := by
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t ↦ t * Real.log t) :=
    Real.convexOn_mul_log
  have h0 : (0 : ℝ) * Real.log 0 = 0 := zero_mul _
  have hineq := fDiv_postProcessSnd_le (fun t ↦ t * Real.log t) hconv h0 p κ
  rw [sum_mul_log_div_eq (postProcessSnd p κ), sum_mul_log_div_eq p] at hineq
  exact hineq

/-- Data processing inequality for Pearson $\chi^2$ mutual information under stochastic
post-processing. -/
theorem pearsonMutualInfo_postProcessSnd_le [Fintype α] [Fintype β] [Fintype γ]
    (p : PMF (α × β)) (κ : β → PMF γ) :
    pearsonMutualInfo (postProcessSnd p κ) ≤ pearsonMutualInfo p := by
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ ↦ t ^ 2) := convexOn_pow 2
  have h0 : (0 : ℝ) ^ 2 = 0 := by norm_num
  have hineq := fDiv_postProcessSnd_le (fun t : ℝ ↦ t ^ 2) hconv h0 p κ
  rw [sum_mul_sq_div_eq (postProcessSnd p κ), sum_mul_sq_div_eq p] at hineq
  linarith

private lemma map_snd_eq_postProcessSnd (p : PMF (α × β)) (g : β → γ) :
    (p.map fun q ↦ (q.1, g q.2)) = postProcessSnd p (fun y ↦ PMF.pure (g y)) := by
  classical
  rw [postProcessSnd_def]
  ext ⟨x, z⟩
  simp only [PMF.map_apply, PMF.bind_apply, PMF.pure_apply]
  refine tsum_congr (α := ENNReal) fun q ↦ ?_
  rw [tsum_eq_single (g q.2)]
  · by_cases h1 : (x, z) = (q.1, g q.2) <;> simp [h1]
  · intro w hw
    simp [hw]

/-- Data processing inequality for Shannon mutual information under deterministic maps. -/
theorem shannonMutualInfo_map_snd_le [Fintype α] [Fintype β] [Fintype γ]
    (p : PMF (α × β)) (g : β → γ) :
    shannonMutualInfo (p.map fun q ↦ (q.1, g q.2)) ≤ shannonMutualInfo p := by
  rw [map_snd_eq_postProcessSnd]
  exact shannonMutualInfo_postProcessSnd_le p _

/-- Data processing inequality for Pearson $\chi^2$ mutual information under deterministic maps. -/
theorem pearsonMutualInfo_map_snd_le [Fintype α] [Fintype β] [Fintype γ]
    (p : PMF (α × β)) (g : β → γ) :
    pearsonMutualInfo (p.map fun q ↦ (q.1, g q.2)) ≤ pearsonMutualInfo p := by
  rw [map_snd_eq_postProcessSnd]
  exact pearsonMutualInfo_postProcessSnd_le p _

/-- Joint law of `(X, Y₁)` when `X ~ P` and `Y₁ ~ k X`. -/
noncomputable def jointTaskReturn (P : PMF X) (k : X → PMF Y₁) : PMF (X × Y₁) :=
  PMF.bind P fun x ↦ PMF.map (fun y₁ ↦ (x, y₁)) (k x)

/-- Definitional unfolding of `jointTaskReturn`. -/
theorem jointTaskReturn_def (P : PMF X) (k : X → PMF Y₁) :
    jointTaskReturn P k = PMF.bind P fun x ↦ PMF.map (fun y₁ ↦ (x, y₁)) (k x) :=
  rfl

/-- Pointwise evaluation of `jointTaskReturn`. -/
@[simp, grind =]
theorem jointTaskReturn_apply (P : PMF X) (k : X → PMF Y₁) (x : X) (y₁ : Y₁) :
    jointTaskReturn P k (x, y₁) = P x * k x y₁ := by
  classical
  rw [jointTaskReturn_def, PMF.bind_apply, tsum_eq_single x]
  · simp [PMF.map_apply]
  · intro x' hx'
    simp [PMF.map_apply, hx'.symm]

/-- First-marginal real probability of `jointTaskReturn P k` equals the task prior `P`. -/
theorem jointTaskReturn_fst_toReal [Finite X] [Finite Y₁]
    (P : PMF X) (k : X → PMF Y₁) (x : X) :
    ((jointTaskReturn P k).map Prod.fst x).toReal = (P x).toReal := by
  let _ := Fintype.ofFinite Y₁
  rw [fst_toReal_eq_sum]
  simp_rw [jointTaskReturn_apply, ENNReal.toReal_mul, ← Finset.mul_sum,
    pmf_toReal_sum_univ (k x), mul_one]

/-- Joint law of two conditionally independent returns `(Y₁, Y₂)` given `X ~ P`:
`Y₁ ~ k₁ X` and `Y₂ ~ k₂ X` independently given `X`. -/
noncomputable def jointPeerReturns (P : PMF X) (k₁ : X → PMF Y₁) (k₂ : X → PMF Y₂) :
    PMF (Y₁ × Y₂) :=
  PMF.bind P fun x ↦ PMF.bind (k₁ x) fun y₁ ↦ PMF.map (fun y₂ ↦ (y₁, y₂)) (k₂ x)

/-- Definitional unfolding of `jointPeerReturns`. -/
theorem jointPeerReturns_def (P : PMF X) (k₁ : X → PMF Y₁) (k₂ : X → PMF Y₂) :
    jointPeerReturns P k₁ k₂ =
      PMF.bind P fun x ↦ PMF.bind (k₁ x) fun y₁ ↦ PMF.map (fun y₂ ↦ (y₁, y₂)) (k₂ x) :=
  rfl

private lemma jointPeerReturns_eq_postProcessSnd (P : PMF X) (k₁ : X → PMF Y₁) (k₂ : X → PMF Y₂) :
    jointPeerReturns P k₁ k₂ = postProcessSnd ((jointTaskReturn P k₁).map Prod.swap) k₂ := by
  classical
  ext ⟨y₁, y₂⟩
  have hlhs : jointPeerReturns P k₁ k₂ (y₁, y₂) = ∑' x : X, P x * (k₁ x y₁ * k₂ x y₂) := by
    rw [jointPeerReturns_def, PMF.bind_apply]
    refine tsum_congr fun x ↦ ?_
    congr 1
    rw [PMF.bind_apply, tsum_eq_single y₁]
    · simp [PMF.map_apply]
    · intro z hz
      simp [PMF.map_apply, hz.symm]
  have hrhs : postProcessSnd ((jointTaskReturn P k₁).map Prod.swap) k₂ (y₁, y₂) =
      ∑' x : X, P x * (k₁ x y₁ * k₂ x y₂) := by
    rw [postProcessSnd_def, PMF.bind_apply]
    have hq : ∀ q : Y₁ × X,
        ((jointTaskReturn P k₁).map Prod.swap q) *
          (PMF.map (fun z ↦ (q.1, z)) (k₂ q.2) (y₁, y₂)) =
        if q.1 = y₁ then P q.2 * (k₁ q.2 y₁ * k₂ q.2 y₂) else 0 := by
      rintro ⟨a, b⟩
      by_cases ha : a = y₁
      · subst ha
        simp only [ite_true]
        have hmap2 : PMF.map (fun z ↦ (a, z)) (k₂ b) (a, y₂) = k₂ b y₂ := by
          simp [PMF.map_apply]
        have hmap1 : (jointTaskReturn P k₁).map Prod.swap (a, b) = P b * k₁ b a := by
          rw [PMF.map_apply, tsum_eq_single (b, a)]
          · simp only [Prod.swap_prod_mk, ite_true, jointTaskReturn_def, PMF.bind_apply,
              PMF.map_apply]
            rw [tsum_eq_single b]
            · simp
            · intro x hx
              simp [hx.symm]
          · rintro ⟨u, v⟩ huv
            split_ifs with h
            · exact absurd (Prod.ext (Prod.mk.inj h).2.symm (Prod.mk.inj h).1.symm) huv
            · rfl
        rw [hmap1, hmap2, mul_assoc]
      · simp [ha, PMF.map_apply, Ne.symm ha]
    simp_rw [hq]
    rw [tsum_prod', tsum_eq_single y₁]
    · simp
    · intro a ha
      simp [ha]
  exact hlhs.trans hrhs.symm

/-- Conditional-independence data processing inequality (`Section 1`): when `Y₁` and `Y₂` are
conditionally independent given `X`, peer/replica mutual information lower-bounds true task
information: $I(Y_1; Y_2) \le I(X; Y_1)$. -/
theorem condIndep_shannonMutualInfo_le [Fintype X] [Fintype Y₁] [Fintype Y₂]
    (P : PMF X) (k₁ : X → PMF Y₁) (k₂ : X → PMF Y₂) :
    shannonMutualInfo (jointPeerReturns P k₁ k₂) ≤ shannonMutualInfo (jointTaskReturn P k₁) := by
  rw [jointPeerReturns_eq_postProcessSnd]
  exact (shannonMutualInfo_postProcessSnd_le _ k₂).trans_eq
    (shannonMutualInfo_comm (jointTaskReturn P k₁))

/-- Conditional-independence data processing inequality for Pearson $\chi^2$ mutual information:
$I_{\chi^2}(Y_1; Y_2) \le I_{\chi^2}(X; Y_1)$. -/
theorem condIndep_pearsonMutualInfo_le [Fintype X] [Fintype Y₁] [Fintype Y₂]
    (P : PMF X) (k₁ : X → PMF Y₁) (k₂ : X → PMF Y₂) :
    pearsonMutualInfo (jointPeerReturns P k₁ k₂) ≤ pearsonMutualInfo (jointTaskReturn P k₁) := by
  rw [jointPeerReturns_eq_postProcessSnd]
  exact (pearsonMutualInfo_postProcessSnd_le _ k₂).trans_eq
    (pearsonMutualInfo_comm (jointTaskReturn P k₁))

end DataProcessing

end Papers.arxiv_2609_20789
