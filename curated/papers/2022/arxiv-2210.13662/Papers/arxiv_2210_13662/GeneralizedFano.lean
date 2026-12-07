module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chuan Guo, Alexandre Sablayrolles, Maziar
   Sanjabi, "Analyzing Privacy Leakage in Machine Learning via Multiple Hypothesis Testing: A
   Lesson From Fano", arXiv:2210.13662 (v2), https://arxiv.org/abs/2210.13662. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Bernoulli
public import Papers.arxiv_2210_13662.DataReconstruction
public import Papers.arxiv_2210_13662.Fano

import PaperLib.InformationTheory.Renyi.SibsonProperties
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Generalized Fano Inequality, Arimoto Data Processing, and Algorithm 2

This module formalizes Appendix A.1 ( in
`sections/appendix.tex:4-67`) of Chuan Guo, Alexandre Sablayrolles,
and Maziar Sanjabi, *"Analyzing Privacy Leakage in Machine Learning via Multiple Hypothesis Testing:
A
Lesson From Fano"* (`arXiv:2210.13662v2`), for all Rényi orders $\alpha \ge 1$ under standard Lean
axioms.

## Main declarations

- **Binary Rényi divergence for all $\alpha \ge 1$**:
  - `binaryRenyiDiv`, `binaryRenyiDiv_def`, `binaryRenyiDiv_one`, `binaryRenyiDiv_of_ne_one`,
    `binaryRenyiDiv_self`, `binaryRenyiDiv_zero_left`, `binaryRenyiDiv_zero_one_sub_inv`,
    `binaryRenyiDiv_nonneg`, `strictAntiOn_binaryRenyiDiv`, `strictMonoOn_binaryRenyiDiv`,
    `continuousOn_binaryRenyiDiv`, `log_card_sub_binaryRenyiDiv_one_eq`: closed-form Bernoulli
    Rényi divergence $D_\alpha(\mathrm{Bernoulli}(t) \Vert \mathrm{Bernoulli}(q))$ extended
    continuously to KL divergence at $\alpha = 1$.
  - `binaryRenyiDiv_eq_toReal_renyiDiv_bernoulli`: exact coupling equating `binaryRenyiDiv α t q`
    to `(InformationTheory.renyiDiv (ENNReal.ofReal α) (ProbabilityTheory.bernoulliMeasure true
    false ⟨t, ht⟩) (ProbabilityTheory.bernoulliMeasure true false ⟨q, hq.1.le, hq.2.le⟩)).toReal`
    for all $\alpha \ge 1$, $t \in [0, 1]$, and $q \in (0, 1)$.
- **Sason–Verdú generalized Fano inequality (Appendix A.1, Eq. 17)**:
  - `arimotoCondEntropy_le_log_card_sub_binaryRenyiDiv`,
    `arimotoCondEntropy_le_log_card_sub_renyiDiv_bernoulli`: $H_\alpha(X \mid Y) \le \log M -
    D_\alpha(\mathrm{Bernoulli}(t) \Vert \mathrm{Bernoulli}(1 - 1/M))$ for all $\alpha \ge 1$,
    expressed both with `binaryRenyiDiv` and directly via `InformationTheory.renyiDiv` on
    `ProbabilityTheory.bernoulliMeasure`.
- **Data processing inequalities for Sibson and Arimoto mutual information**:
  - `sibsonMutualInfo_escort_comp_le`, `arimotoMutualInfo_comp_le`: post-processing monotonicity
    $I_\alpha(X_\alpha, \eta \circ_k \kappa) \le I_\alpha(X_\alpha, \kappa)$ on arbitrary
    measurable spaces and $I_\alpha(X; \eta(Y)) \le I_\alpha(X; Y)$ on finite discrete spaces for
    all $\alpha > 0$, deduced from `InformationTheory.sibsonMutualInfo_comp_right_le`.
- **Algorithm 2 (, $\mu$) for all $\alpha \ge 1$**:
  - `genFanoEpsFunc`, `genFanoEpsFunc_def`, `genFanoEpsFunc_one_eq_fanoEpsFunc`,
    `genFanoEpsFunc_attackErrorProb_nonpos`, `genFanoEpsFunc_attackErrorProb_nonpos_of_sibson`,
    `genFanoEpsFunc_zero`, `genFanoEpsFunc_one_sub_inv`, `genFanoEpsFunc_one_sub_inv_nonpos`,
    `strictAntiOn_genFanoEpsFunc`, `continuousOn_genFanoEpsFunc`: generalized Fano constraint
    $f_\mu(t)$ (formalized with `ε`), endpoint checks, monotonicity, and finite/general-$Y$ bounds.
  - `genFanoMinError`, `genFanoMinError_def`, `genFanoMinError_one_eq_fanoMinError`,
    `genFanoMinError_mem_Icc`, `genFanoEpsFunc_genFanoMinError_nonpos`,
    `genFanoMinError_eq_zero_of_le`, `genFanoEpsFunc_genFanoMinError_eq_zero`,
    `genFanoMinError_pos`, `genFanoMinError_le_of_genFanoEpsFunc_nonpos`,
    `genFanoEpsFunc_le_zero_iff_genFanoMinError_le`,
    `zero_lt_genFanoEpsFunc_iff_lt_genFanoMinError`, `genFanoMinError_eq_sInf_Icc_zero_one`,
    `genFanoBisect`, `genFanoBisect_def`, `genFanoBisect_zero`, `genFanoBisect_succ`,
    `genFanoBisect_invariant`, `abs_genFanoBisect_mid_sub_genFanoMinError_le`: minimum feasible
    error $t_\alpha^*$, root/sign characterizations, $[0, 1]$ equivalence, and Algorithm 2
    bisection.
  - `genFanoAdvantageBound`, `genFanoAdvantageBound_def`, `genFanoAdvantageBound_of_le`,
    `genFanoAdvantageBound_of_lt`, `genFanoAdvantageBound_eq_advantageFromError`,
    `genFanoAdvantageBound_one_eq_fanoAdvantageBound`, `attackAdvantage_le_genFanoAdvantageBound`,
    `randAttackAdvantage_le_genFanoAdvantageBound`,
    `attackAdvantage_le_genFanoAdvantageBound_of_sibson`,
    `randAttackAdvantage_le_genFanoAdvantageBound_of_sibson`: deterministic and randomized
    reconstruction advantage bounds for $\alpha \ge 1$ on finite and arbitrary measurable output
    spaces, recovering Algorithm 1 at $\alpha = 1$.

## Source correspondence

- Appendix A.1 ( in
  `sections/appendix.tex:4-67`):
  - Sason–Verdú generalized Fano inequality (, Eq. 17, lines 45–48):
    `binaryRenyiDiv`, `binaryRenyiDiv_eq_toReal_renyiDiv_bernoulli`,
    `arimotoCondEntropy_le_log_card_sub_binaryRenyiDiv`,
    `arimotoCondEntropy_le_log_card_sub_renyiDiv_bernoulli`.
  - Algorithm 2 (, lines 52–67, parameter $\mu$ formalized
    with `ε`) and $\alpha = 1$ reduction to Algorithm 1: `sibsonMutualInfo_escort_comp_le`,
    `genFanoEpsFunc`, `genFanoMinError`, `genFanoBisect`, `genFanoBisect_invariant`,
    `abs_genFanoBisect_mid_sub_genFanoMinError_le`, `genFanoAdvantageBound`,
    `attackAdvantage_le_genFanoAdvantageBound`, `randAttackAdvantage_le_genFanoAdvantageBound`,
    `attackAdvantage_le_genFanoAdvantageBound_of_sibson`,
    `randAttackAdvantage_le_genFanoAdvantageBound_of_sibson`.

## Formalization notes

None.
-/

public section
noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2210_13662

/-! ### Private Helpers -/

section PrivateHelpers

private lemma one_sub_inv_nonneg_of_two_le {M : ℕ} (hM : 2 ≤ M) : 0 ≤ 1 - (M : ℝ)⁻¹ := by
  have hM_real : (2 : ℝ) ≤ M := Nat.ofNat_le_cast.mpr hM
  have : (M : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  linarith

private lemma one_sub_inv_mem_Ioo_of_two_le {M : ℕ} (hM : 2 ≤ M) :
    1 - (M : ℝ)⁻¹ ∈ Set.Ioo (0 : ℝ) 1 := by
  have hM_real : (2 : ℝ) ≤ M := Nat.ofNat_le_cast.mpr hM
  have hMinv_pos : 0 < (M : ℝ)⁻¹ := by positivity
  have hMinv_lt : (M : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  exact ⟨by linarith, by linarith⟩

end PrivateHelpers

/-! ### Binary Rényi Divergence for $\alpha \ge 1$ -/

section BinaryRenyiDivergence

/-- **Binary Rényi divergence** $D_\alpha(\mathrm{Bernoulli}(t) \Vert \mathrm{Bernoulli}(q))$
between Bernoulli distributions with parameters $t$ and $q$, defined by KL divergence at
$\alpha = 1$ and $\frac{1}{\alpha - 1} \log(t^\alpha q^{1-\alpha} + (1-t)^\alpha
(1-q)^{1-\alpha})$ for $\alpha \ne 1$. -/
noncomputable def binaryRenyiDiv (α t q : ℝ) : ℝ :=
  if α = 1 then
    t * Real.log (t / q) + (1 - t) * Real.log ((1 - t) / (1 - q))
  else
    (α - 1)⁻¹ * Real.log (t ^ α * q ^ (1 - α) + (1 - t) ^ α * (1 - q) ^ (1 - α))

/-- Definitional unfolding of `binaryRenyiDiv`. -/
lemma binaryRenyiDiv_def (α t q : ℝ) :
    binaryRenyiDiv α t q =
      if α = 1 then
        t * Real.log (t / q) + (1 - t) * Real.log ((1 - t) / (1 - q))
      else
        (α - 1)⁻¹ * Real.log (t ^ α * q ^ (1 - α) + (1 - t) ^ α * (1 - q) ^ (1 - α)) := by rfl

/-- At order $\alpha = 1$, `binaryRenyiDiv 1 t q` reduces to the binary Kullback–Leibler
divergence $t \log(t / q) + (1 - t) \log((1 - t) / (1 - q))$. -/
@[simp, grind =]
theorem binaryRenyiDiv_one (t q : ℝ) :
    binaryRenyiDiv 1 t q = t * Real.log (t / q) + (1 - t) * Real.log ((1 - t) / (1 - q)) := by
  simp [binaryRenyiDiv_def]

/-- For $\alpha \ne 1$, `binaryRenyiDiv α t q` equals
$\frac{1}{\alpha - 1} \log\bigl(t^\alpha q^{1-\alpha} + (1 - t)^\alpha (1 - q)^{1-\alpha}\bigr)$.
-/
theorem binaryRenyiDiv_of_ne_one {α : ℝ} (hα : α ≠ 1) (t q : ℝ) :
    binaryRenyiDiv α t q =
      (α - 1)⁻¹ * Real.log (t ^ α * q ^ (1 - α) + (1 - t) ^ α * (1 - q) ^ (1 - α)) := by
  simp [binaryRenyiDiv_def, hα]

private noncomputable def binaryRenyiInner (α t q : ℝ) : ℝ :=
  t ^ α * q ^ (1 - α) + (1 - t) ^ α * (1 - q) ^ (1 - α)

private lemma binaryRenyiInner_self (α : ℝ) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    binaryRenyiInner α q q = 1 := by
  rw [binaryRenyiInner, ← Real.rpow_add hq.1, ← Real.rpow_add (sub_pos.2 hq.2),
    add_sub_cancel, Real.rpow_one, Real.rpow_one, add_sub_cancel]

private lemma binaryRenyiDiv_eq_mul_log_inner {α : ℝ} (hα : α ≠ 1) (t q : ℝ) :
    binaryRenyiDiv α t q = (α - 1)⁻¹ * Real.log (binaryRenyiInner α t q) := by
  rw [binaryRenyiDiv_of_ne_one hα, binaryRenyiInner]

private lemma binaryRenyiDiv_one_eq_expanded (t : ℝ) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    binaryRenyiDiv 1 t q =
      (t * Real.log t - t * Real.log q) +
        ((1 - t) * Real.log (1 - t) - (1 - t) * Real.log (1 - q)) := by
  have hq0 : q ≠ 0 := hq.1.ne'
  have hq1 : 1 - q ≠ 0 := (sub_pos.2 hq.2).ne'
  rw [binaryRenyiDiv_one]
  congr 1
  · by_cases ht : t = 0
    · simp [ht]
    · rw [Real.log_div ht hq0]; ring
  · by_cases h1t : 1 - t = 0
    · simp [h1t]
    · rw [Real.log_div h1t hq1]; ring

/-- The binary Rényi divergence vanishes when the two Bernoulli parameters coincide
($t = q \in (0, 1)$). -/
@[simp, grind =]
theorem binaryRenyiDiv_self (α : ℝ) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    binaryRenyiDiv α q q = 0 := by
  by_cases hα : α = 1
  · subst hα
    rw [binaryRenyiDiv_one, div_self hq.1.ne', div_self (sub_pos.2 hq.2).ne']
    simp
  · rw [binaryRenyiDiv_eq_mul_log_inner hα, binaryRenyiInner_self α hq, Real.log_one, mul_zero]

/-- Evaluation of binary Rényi divergence at $t = 0$ for $\alpha \ge 1$ and $q \in (0, 1)$:
$D_\alpha(\mathrm{Bernoulli}(0) \Vert \mathrm{Bernoulli}(q)) = -\log(1 - q)$. -/
theorem binaryRenyiDiv_zero_left {α : ℝ} (hα : 1 ≤ α) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    binaryRenyiDiv α 0 q = -Real.log (1 - q) := by
  rcases hα.eq_or_lt with rfl | hα_lt
  · rw [binaryRenyiDiv_one, zero_mul, zero_add, sub_zero, one_mul, one_div, Real.log_inv]
  · have hα0 : α ≠ 0 := (zero_lt_one.trans hα_lt).ne'
    have hα1 : α - 1 ≠ 0 := (sub_pos.2 hα_lt).ne'
    rw [binaryRenyiDiv_of_ne_one hα_lt.ne', Real.zero_rpow hα0, zero_mul, zero_add, sub_zero,
      Real.one_rpow, one_mul, Real.log_rpow (sub_pos.2 hq.2)]
    field_simp; ring

/-- Evaluation of binary Rényi divergence at $t = 0$ and $q = 1 - 1/M$ for $\alpha \ge 1$ and
$M \ge 2$: $D_\alpha(\mathrm{Bernoulli}(0) \Vert \mathrm{Bernoulli}(1 - 1/M)) = \log M$. -/
theorem binaryRenyiDiv_zero_one_sub_inv {α : ℝ} (hα : 1 ≤ α) {M : ℕ} (hM : 2 ≤ M) :
    binaryRenyiDiv α 0 (1 - (M : ℝ)⁻¹) = Real.log (M : ℝ) := by
  rw [binaryRenyiDiv_zero_left hα (one_sub_inv_mem_Ioo_of_two_le hM),
    show 1 - (1 - (M : ℝ)⁻¹) = (M : ℝ)⁻¹ by ring, Real.log_inv, neg_neg]

private lemma continuous_binaryRenyiInner {α : ℝ} (hα : 1 < α) (q : ℝ) :
    Continuous (fun t ↦ binaryRenyiInner α t q) := by
  unfold binaryRenyiInner
  have : 0 ≤ α := (zero_lt_one.trans hα).le
  fun_prop

private lemma hasDerivAt_binaryRenyiInner {α : ℝ} (hα : 1 < α) (t q : ℝ) :
    HasDerivAt (fun u ↦ binaryRenyiInner α u q)
      (α * (t ^ (α - 1) * q ^ (1 - α) - (1 - t) ^ (α - 1) * (1 - q) ^ (1 - α))) t := by
  unfold binaryRenyiInner
  have h1 : HasDerivAt (fun u : ℝ ↦ u ^ α * q ^ (1 - α))
      ((1 * α * t ^ (α - 1)) * q ^ (1 - α)) t :=
    ((hasDerivAt_id t).rpow_const (Or.inr hα.le)).mul_const (q ^ (1 - α))
  have h2 : HasDerivAt (fun u : ℝ ↦ (1 - u) ^ α * (1 - q) ^ (1 - α))
      (((-1) * α * (1 - t) ^ (α - 1)) * (1 - q) ^ (1 - α)) t :=
    ((HasDerivAt.const_sub 1 (hasDerivAt_id t)).rpow_const (Or.inr hα.le)).mul_const
      ((1 - q) ^ (1 - α))
  convert h1.add h2 using 1; ring

private lemma strictAntiOn_binaryRenyiInner {α : ℝ} (hα : 1 < α) {q : ℝ}
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    StrictAntiOn (fun t ↦ binaryRenyiInner α t q) (Set.Icc 0 q) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 q)
    (continuous_binaryRenyiInner hα q).continuousOn fun t ht ↦ ?_
  rw [interior_Icc] at ht; rw [(hasDerivAt_binaryRenyiInner hα t q).deriv]
  have hα_pos : 0 < α := zero_lt_one.trans hα; have hα1_pos : 0 < α - 1 := sub_pos.2 hα
  have hq0 : 0 < q := hq.1; have hq1 : 0 < 1 - q := sub_pos.2 hq.2; have ht0 : 0 < t := ht.1
  have ht1 : 0 < 1 - t := by linarith [ht.2, hq.2]
  have hrew1 : t ^ (α - 1) * q ^ (1 - α) = (t / q) ^ (α - 1) := by
    rw [Real.div_rpow ht0.le hq0.le, div_eq_mul_inv, ← Real.rpow_neg hq0.le, neg_sub]
  have hrew2 : (1 - t) ^ (α - 1) * (1 - q) ^ (1 - α) = ((1 - t) / (1 - q)) ^ (α - 1) := by
    rw [Real.div_rpow ht1.le hq1.le, div_eq_mul_inv, ← Real.rpow_neg hq1.le, neg_sub]
  rw [hrew1, hrew2]
  have hrpow : (t / q) ^ (α - 1) < ((1 - t) / (1 - q)) ^ (α - 1) :=
    Real.rpow_lt_rpow (div_nonneg ht0.le hq0.le)
      (((div_lt_one hq0).2 ht.2).trans ((one_lt_div hq1).2 (by linarith [ht.2]))) hα1_pos
  exact mul_neg_of_pos_of_neg hα_pos (sub_neg.2 hrpow)

private lemma strictMonoOn_binaryRenyiInner {α : ℝ} (hα : 1 < α) {q : ℝ}
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    StrictMonoOn (fun t ↦ binaryRenyiInner α t q) (Set.Icc q 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc q 1)
    (continuous_binaryRenyiInner hα q).continuousOn fun t ht ↦ ?_
  rw [interior_Icc] at ht; rw [(hasDerivAt_binaryRenyiInner hα t q).deriv]
  have hα_pos : 0 < α := zero_lt_one.trans hα; have hα1_pos : 0 < α - 1 := sub_pos.2 hα
  have hq0 : 0 < q := hq.1; have hq1 : 0 < 1 - q := sub_pos.2 hq.2
  have ht0 : 0 < t := hq0.trans ht.1; have ht1 : 0 < 1 - t := sub_pos.2 ht.2
  have hrew1 : t ^ (α - 1) * q ^ (1 - α) = (t / q) ^ (α - 1) := by
    rw [Real.div_rpow ht0.le hq0.le, div_eq_mul_inv, ← Real.rpow_neg hq0.le, neg_sub]
  have hrew2 : (1 - t) ^ (α - 1) * (1 - q) ^ (1 - α) = ((1 - t) / (1 - q)) ^ (α - 1) := by
    rw [Real.div_rpow ht1.le hq1.le, div_eq_mul_inv, ← Real.rpow_neg hq1.le, neg_sub]
  rw [hrew1, hrew2]
  have hrpow : ((1 - t) / (1 - q)) ^ (α - 1) < (t / q) ^ (α - 1) :=
    Real.rpow_lt_rpow (div_nonneg ht1.le hq1.le)
      (((div_lt_one hq1).2 (by linarith [ht.1])).trans ((one_lt_div hq0).2 ht.1)) hα1_pos
  exact mul_pos hα_pos (sub_pos.2 hrpow)

private lemma one_le_binaryRenyiInner {α : ℝ} (hα : 1 < α) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    1 ≤ binaryRenyiInner α t q := by
  rw [← binaryRenyiInner_self α hq]
  rcases le_total t q with hle | hge
  · exact (strictAntiOn_binaryRenyiInner hα hq).antitoneOn ⟨ht.1, hle⟩ ⟨hq.1.le, le_rfl⟩ hle
  · exact (strictMonoOn_binaryRenyiInner hα hq).monotoneOn ⟨le_rfl, hq.2.le⟩ ⟨hge, ht.2⟩ hge

private lemma continuous_binaryRenyiDiv_one {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    Continuous (fun t ↦ binaryRenyiDiv 1 t q) := by
  have heq : (fun t ↦ binaryRenyiDiv 1 t q) =
      fun t ↦ (t * Real.log t - t * Real.log q) +
        ((1 - t) * Real.log (1 - t) - (1 - t) * Real.log (1 - q)) :=
    funext fun t ↦ binaryRenyiDiv_one_eq_expanded t hq
  rw [heq]
  have hc1 : Continuous (fun t : ℝ ↦ (1 - t) * Real.log (1 - t)) :=
    Real.continuous_mul_log.comp (continuous_const.sub continuous_id)
  exact (Real.continuous_mul_log.sub (continuous_id.mul continuous_const)).add
    (hc1.sub ((continuous_const.sub continuous_id).mul continuous_const))

private lemma hasDerivAt_binaryRenyiDiv_one {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    {t : ℝ} (ht0 : t ≠ 0) (ht1 : 1 - t ≠ 0) :
    HasDerivAt (fun u ↦ binaryRenyiDiv 1 u q)
      (Real.log (t / q) - Real.log ((1 - t) / (1 - q))) t := by
  have heq : (fun u ↦ binaryRenyiDiv 1 u q) =
      fun u ↦ (u * Real.log u - u * Real.log q) +
        ((1 - u) * Real.log (1 - u) - (1 - u) * Real.log (1 - q)) :=
    funext fun u ↦ binaryRenyiDiv_one_eq_expanded u hq
  rw [heq]
  have h1 := (Real.hasDerivAt_mul_log ht0).sub ((hasDerivAt_id t).mul_const (Real.log q))
  have h2a := (Real.hasDerivAt_mul_log ht1).comp t
    ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t))
  have h2b := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const (Real.log (1 - q))
  convert h1.add (h2a.sub h2b) using 1
  · ext u; simp
  · rw [Real.log_div ht0 hq.1.ne', Real.log_div ht1 (sub_pos.2 hq.2).ne']
    ring

/-- Strict decreasing property of $t \mapsto D_\alpha(\mathrm{Bernoulli}(t) \Vert
\mathrm{Bernoulli}(q))$ on $[0, q]$ for $\alpha \ge 1$ and $q \in (0, 1)$. -/
theorem strictAntiOn_binaryRenyiDiv {α : ℝ} (hα : 1 ≤ α) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    StrictAntiOn (fun t ↦ binaryRenyiDiv α t q) (Set.Icc 0 q) := by
  rcases hα.eq_or_lt with rfl | hα_lt
  · refine strictAntiOn_of_deriv_neg (convex_Icc 0 q)
      (continuous_binaryRenyiDiv_one hq).continuousOn fun t ht ↦ ?_
    rw [interior_Icc] at ht
    have h1t : 0 < 1 - t := by linarith [ht.2, hq.2]
    rw [(hasDerivAt_binaryRenyiDiv_one hq ht.1.ne' h1t.ne').deriv]
    have hlt1 : Real.log (t / q) < 0 :=
      Real.log_neg (div_pos ht.1 hq.1) ((div_lt_one hq.1).2 ht.2)
    have hgt1 : 0 < Real.log ((1 - t) / (1 - q)) :=
      Real.log_pos ((one_lt_div (sub_pos.2 hq.2)).2 (by linarith [ht.2]))
    linarith
  · intro t₁ ht₁ t₂ ht₂ hlt
    dsimp only
    rw [binaryRenyiDiv_eq_mul_log_inner hα_lt.ne', binaryRenyiDiv_eq_mul_log_inner hα_lt.ne']
    have h2_ge1 : 1 ≤ binaryRenyiInner α t₂ q :=
      one_le_binaryRenyiInner hα_lt hq ⟨ht₂.1, ht₂.2.trans hq.2.le⟩
    exact mul_lt_mul_of_pos_left
      (Real.log_lt_log (zero_lt_one.trans_le h2_ge1)
        (strictAntiOn_binaryRenyiInner hα_lt hq ht₁ ht₂ hlt))
      (inv_pos.2 (sub_pos.2 hα_lt))

/-- Strict increasing property of $t \mapsto D_\alpha(\mathrm{Bernoulli}(t) \Vert
\mathrm{Bernoulli}(q))$ on $[q, 1]$ for $\alpha \ge 1$ and $q \in (0, 1)$. -/
theorem strictMonoOn_binaryRenyiDiv {α : ℝ} (hα : 1 ≤ α) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    StrictMonoOn (fun t ↦ binaryRenyiDiv α t q) (Set.Icc q 1) := by
  rcases hα.eq_or_lt with rfl | hα_lt
  · refine strictMonoOn_of_deriv_pos (convex_Icc q 1)
      (continuous_binaryRenyiDiv_one hq).continuousOn fun t ht ↦ ?_
    rw [interior_Icc] at ht
    have ht0 : 0 < t := hq.1.trans ht.1
    have h1t : 0 < 1 - t := sub_pos.2 ht.2
    rw [(hasDerivAt_binaryRenyiDiv_one hq ht0.ne' h1t.ne').deriv]
    have hlt1 : Real.log ((1 - t) / (1 - q)) < 0 :=
      Real.log_neg (div_pos h1t (sub_pos.2 hq.2))
        ((div_lt_one (sub_pos.2 hq.2)).2 (by linarith [ht.1]))
    have hgt1 : 0 < Real.log (t / q) :=
      Real.log_pos ((one_lt_div hq.1).2 ht.1)
    linarith
  · intro t₁ ht₁ t₂ ht₂ hlt
    dsimp only
    rw [binaryRenyiDiv_eq_mul_log_inner hα_lt.ne', binaryRenyiDiv_eq_mul_log_inner hα_lt.ne']
    have h1_ge1 : 1 ≤ binaryRenyiInner α t₁ q :=
      one_le_binaryRenyiInner hα_lt hq ⟨hq.1.le.trans ht₁.1, ht₁.2⟩
    exact mul_lt_mul_of_pos_left
      (Real.log_lt_log (zero_lt_one.trans_le h1_ge1)
        (strictMonoOn_binaryRenyiInner hα_lt hq ht₁ ht₂ hlt))
      (inv_pos.2 (sub_pos.2 hα_lt))

/-- Nonnegativity of binary Rényi divergence
$D_\alpha(\mathrm{Bernoulli}(t) \Vert \mathrm{Bernoulli}(q)) \ge 0$ for $\alpha \ge 1$,
$q \in (0, 1)$, and $t \in [0, 1]$. -/
theorem binaryRenyiDiv_nonneg {α : ℝ} (hα : 1 ≤ α) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ binaryRenyiDiv α t q := by
  rw [← binaryRenyiDiv_self α hq]
  rcases le_total t q with hle | hge
  · exact (strictAntiOn_binaryRenyiDiv hα hq).antitoneOn ⟨ht.1, hle⟩ ⟨hq.1.le, le_rfl⟩ hle
  · exact (strictMonoOn_binaryRenyiDiv hα hq).monotoneOn ⟨le_rfl, hq.2.le⟩ ⟨hge, ht.2⟩ hge

/-- Continuity of $t \mapsto D_\alpha(\mathrm{Bernoulli}(t) \Vert \mathrm{Bernoulli}(q))$ on
$[0, 1]$ for $\alpha \ge 1$ and $q \in (0, 1)$. -/
theorem continuousOn_binaryRenyiDiv {α : ℝ} (hα : 1 ≤ α) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    ContinuousOn (fun t ↦ binaryRenyiDiv α t q) (Set.Icc 0 1) := by
  rcases hα.eq_or_lt with rfl | hα_lt
  · exact (continuous_binaryRenyiDiv_one hq).continuousOn
  · have heq : Set.EqOn (fun t ↦ binaryRenyiDiv α t q)
        (fun t ↦ (α - 1)⁻¹ * Real.log (binaryRenyiInner α t q)) (Set.Icc 0 1) :=
      fun t _ ↦ binaryRenyiDiv_eq_mul_log_inner hα_lt.ne' t q
    refine (continuousOn_const.mul
      ((continuous_binaryRenyiInner hα_lt q).continuousOn.log fun t ht ↦ ?_)).congr heq
    exact (zero_lt_one.trans_le (one_le_binaryRenyiInner hα_lt hq ht)).ne'

/-- Coupling between `binaryRenyiDiv` and `InformationTheory.renyiDiv` on Bernoulli measures:
for all $\alpha \ge 1$, $t \in [0, 1]$, and $q \in (0, 1)$, `binaryRenyiDiv α t q` equals
`(InformationTheory.renyiDiv (ENNReal.ofReal α) (ProbabilityTheory.bernoulliMeasure true false
⟨t, ht⟩) (ProbabilityTheory.bernoulliMeasure true false ⟨q, hq.1.le, hq.2.le⟩)).toReal`. -/
theorem binaryRenyiDiv_eq_toReal_renyiDiv_bernoulli {α t q : ℝ} (hα : 1 ≤ α)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    binaryRenyiDiv α t q =
      (InformationTheory.renyiDiv (ENNReal.ofReal α)
        (ProbabilityTheory.bernoulliMeasure true false ⟨t, ht⟩)
        (ProbabilityTheory.bernoulliMeasure true false ⟨q, hq.1.le, hq.2.le⟩)).toReal := by
  let pt : unitInterval := ⟨t, ht⟩
  let pq : unitInterval := ⟨q, hq.1.le, hq.2.le⟩
  let μ : Measure Bool := ProbabilityTheory.bernoulliMeasure true false pt
  let ν : Measure Bool := ProbabilityTheory.bernoulliMeasure true false pq
  have hμ_true : μ {true} = ENNReal.ofReal t := by
    rw [ProbabilityTheory.bernoulliMeasure_apply_of_mem_of_notMem pt
      (measurableSet_singleton true) rfl (by simp), ENNReal.ofReal_eq_coe_nnreal ht.1]
    rfl
  have hμ_false : μ {false} = ENNReal.ofReal (1 - t) := by
    rw [ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_mem pt
      (measurableSet_singleton false) (by simp) rfl,
      ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.2 ht.2)]
    rfl
  have hν_true : ν {true} = ENNReal.ofReal q := by
    rw [ProbabilityTheory.bernoulliMeasure_apply_of_mem_of_notMem pq
      (measurableSet_singleton true) rfl (by simp), ENNReal.ofReal_eq_coe_nnreal hq.1.le]
    rfl
  have hν_false : ν {false} = ENNReal.ofReal (1 - q) := by
    rw [ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_mem pq
      (measurableSet_singleton false) (by simp) rfl,
      ENNReal.ofReal_eq_coe_nnreal (sub_pos.2 hq.2).le]
    rfl
  have hμ_real_true : μ.real {true} = t := by
    rw [Measure.real, hμ_true, ENNReal.toReal_ofReal ht.1]
  have hμ_real_false : μ.real {false} = 1 - t := by
    rw [Measure.real, hμ_false, ENNReal.toReal_ofReal (sub_nonneg.2 ht.2)]
  have hν_real_true : ν.real {true} = q := by
    rw [Measure.real, hν_true, ENNReal.toReal_ofReal hq.1.le]
  have hν_real_false : ν.real {false} = 1 - q := by
    rw [Measure.real, hν_false, ENNReal.toReal_ofReal (sub_pos.2 hq.2).le]
  have hν_ne : ∀ b : Bool, ν {b} ≠ 0 := fun b ↦ by
    cases b
    · rw [hν_false]; exact (ENNReal.ofReal_pos.2 (sub_pos.2 hq.2)).ne'
    · rw [hν_true]; exact (ENNReal.ofReal_pos.2 hq.1).ne'
  rcases hα.eq_or_lt with rfl | hα_lt
  · rw [binaryRenyiDiv_one, ENNReal.ofReal_one, InformationTheory.renyiDiv_one,
      TauCeti.klDiv_eq_ofReal_sum_log_singleton hν_ne, probReal_univ, probReal_univ,
      add_sub_cancel_right, Fintype.sum_bool, hμ_real_true, hμ_real_false, hν_real_true,
      hν_real_false]
    have hnn : 0 ≤ t * Real.log (t / q) + (1 - t) * Real.log ((1 - t) / (1 - q)) := by
      simpa [binaryRenyiDiv_one] using binaryRenyiDiv_nonneg le_rfl hq ht
    exact (ENNReal.toReal_ofReal hnn).symm
  · have hα_pos : 0 < α := zero_lt_one.trans hα_lt
    have hI_ge1 : 1 ≤ binaryRenyiInner α t q := one_le_binaryRenyiInner hα_lt hq ht
    have hI_pos : 0 < binaryRenyiInner α t q := zero_lt_one.trans_le hI_ge1
    have hhell : InformationTheory.hellingerIntegral α μ ν =
        ENNReal.ofReal (binaryRenyiInner α t q) := by
      rw [InformationTheory.hellingerIntegral_fintype_of_one_lt μ hα_lt,
        ite_eq_left fun b hb ↦ (hν_ne b hb).elim]
      have hfilt : Finset.univ.filter (fun b : Bool ↦ 0 < ν {b}) = Finset.univ :=
        Finset.filter_true_of_mem fun b _ ↦ pos_iff_ne_zero.2 (hν_ne b)
      rw [hfilt, Fintype.sum_bool, hμ_true, hμ_false, hν_true, hν_false,
        ENNReal.ofReal_rpow_of_nonneg ht.1 hα_pos.le,
        ENNReal.ofReal_rpow_of_nonneg (sub_nonneg.2 ht.2) hα_pos.le,
        ENNReal.ofReal_rpow_of_pos hq.1, ENNReal.ofReal_rpow_of_pos (sub_pos.2 hq.2),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.1 α),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (sub_nonneg.2 ht.2) α),
        ← ENNReal.ofReal_add
          (mul_nonneg (Real.rpow_nonneg ht.1 α) (Real.rpow_nonneg hq.1.le (1 - α)))
          (mul_nonneg (Real.rpow_nonneg (sub_nonneg.2 ht.2) α)
            (Real.rpow_nonneg (sub_pos.2 hq.2).le (1 - α))),
        binaryRenyiInner]
    have hnn : 0 ≤ (α - 1)⁻¹ * Real.log (binaryRenyiInner α t q) :=
      mul_nonneg (inv_nonneg.2 (sub_nonneg.2 hα_lt.le)) (Real.log_nonneg hI_ge1)
    rw [InformationTheory.renyiDiv_ofReal hα_pos hα_lt.ne', hhell,
      ENNReal.log_ofReal, ite_eq_right hI_pos.not_ge, ← EReal.coe_mul, EReal.real_coe_toENNReal,
      ENNReal.toReal_ofReal hnn, binaryRenyiDiv_eq_mul_log_inner hα_lt.ne']

/-- Reduction of $\log M - D_1(\mathrm{Bernoulli}(t) \Vert \mathrm{Bernoulli}(1 - 1/M))$ to
the classical Fano right-hand side $h_{\mathrm{bin}}(t) + t \log(M - 1)$ for $M \ge 2$ and
$t \in [0, 1]$. -/
theorem log_card_sub_binaryRenyiDiv_one_eq {M : ℕ} (hM : 2 ≤ M) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Real.log (M : ℝ) - binaryRenyiDiv 1 t (1 - (M : ℝ)⁻¹) =
      Real.binEntropy t + t * Real.log ((M : ℝ) - 1) := by
  have hM_real : (2 : ℝ) ≤ M := Nat.ofNat_le_cast.mpr hM
  have hM_pos : 0 < (M : ℝ) := by linarith
  have hM1_pos : 0 < (M : ℝ) - 1 := by linarith
  have hq : 1 - (M : ℝ)⁻¹ = ((M : ℝ) - 1) / (M : ℝ) := by field_simp
  have h1q : 1 - (1 - (M : ℝ)⁻¹) = (M : ℝ)⁻¹ := by ring
  have hterm1 : t * Real.log (t / (((M : ℝ) - 1) / (M : ℝ))) =
      t * (Real.log t - Real.log ((M : ℝ) - 1) + Real.log (M : ℝ)) := by
    rcases ht.1.eq_or_lt with rfl | ht_pos
    · simp
    · rw [Real.log_div ht_pos.ne' (div_pos hM1_pos hM_pos).ne',
        Real.log_div hM1_pos.ne' hM_pos.ne']
      ring
  have hterm2 : (1 - t) * Real.log ((1 - t) / (M : ℝ)⁻¹) =
      (1 - t) * (Real.log (1 - t) + Real.log (M : ℝ)) := by
    rcases (sub_nonneg.2 ht.2).eq_or_lt with h1t | h1t_pos
    · simp [← h1t]
    · rw [Real.log_div h1t_pos.ne' (inv_pos.2 hM_pos).ne', Real.log_inv]; ring
  rw [binaryRenyiDiv_one, h1q, hq, hterm1, hterm2,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]
  ring

end BinaryRenyiDivergence

/-! ### Sason–Verdú Generalized Fano Inequality (Appendix A.1, Eq. 17) -/

section GeneralizedFanoInequality

variable {ι Y : Type*}

private lemma log_card_sub_binaryRenyiDiv_eq {α t : ℝ} {M : ℕ} (hM : 2 ≤ M) (hα : 1 < α)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Real.log (M : ℝ) - binaryRenyiDiv α t (1 - (M : ℝ)⁻¹) = (α / (1 - α)) *
        Real.log (((1 - t) ^ α + t ^ α * ((M : ℝ) - 1) ^ (1 - α)) ^ α⁻¹) := by
  have hM_real : (2 : ℝ) ≤ M := Nat.ofNat_le_cast.mpr hM
  have hM_pos : 0 < (M : ℝ) := by linarith
  have hM1_pos : 0 < (M : ℝ) - 1 := by linarith
  have hα_pos : 0 < α := zero_lt_one.trans hα
  have hα1 : α - 1 ≠ 0 := (sub_pos.2 hα).ne'
  have h1α : 1 - α ≠ 0 := (sub_neg.2 hα).ne
  set S : ℝ := (1 - t) ^ α + t ^ α * ((M : ℝ) - 1) ^ (1 - α)
  have hS_pos : 0 < S := by
    dsimp [S]
    rcases le_or_gt t 2⁻¹ with hle | _
    · exact add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos (by linarith) α)
        (mul_nonneg (Real.rpow_nonneg ht.1 α) (Real.rpow_nonneg hM1_pos.le (1 - α)))
    · exact add_pos_of_nonneg_of_pos (Real.rpow_nonneg (sub_nonneg.2 ht.2) α)
        (mul_pos (Real.rpow_pos_of_pos (by linarith) α) (Real.rpow_pos_of_pos hM1_pos (1 - α)))
  have hinner : binaryRenyiInner α t (1 - (M : ℝ)⁻¹) = (M : ℝ) ^ (α - 1) * S := by
    dsimp [binaryRenyiInner, S]
    have hq_eq : 1 - (M : ℝ)⁻¹ = ((M : ℝ) - 1) / (M : ℝ) := by field_simp
    have h1q_eq : 1 - (1 - (M : ℝ)⁻¹) = (M : ℝ)⁻¹ := by ring
    rw [h1q_eq, hq_eq, Real.div_rpow hM1_pos.le hM_pos.le,
      Real.inv_rpow hM_pos.le, ← Real.rpow_neg hM_pos.le, neg_sub, div_eq_mul_inv,
      ← Real.rpow_neg hM_pos.le, neg_sub]
    ring
  rw [binaryRenyiDiv_eq_mul_log_inner hα.ne', hinner,
    Real.log_mul (Real.rpow_pos_of_pos hM_pos (α - 1)).ne' hS_pos.ne',
    Real.log_rpow hM_pos, Real.log_rpow hS_pos]
  have hα_ne : α ≠ 0 := hα_pos.ne'
  field_simp; ring

/-- **Sason–Verdú Generalized Fano Inequality**: on finite discrete input and output spaces with
$M = |\iota| \ge 2$ and Rényi order $\alpha \ge 1$, for any prior $p : \mathrm{PMF}\,\iota$, any
Markov mechanism kernel $\kappa : \iota \leadsto Y$, and any estimator $\hat{g} : Y \to \iota$
with error probability $t = \mathbb{P}(\hat{g}(h) \ne k)$, $H_\alpha(X \mid Y) \le \log M -
D_\alpha(\mathrm{Bernoulli}(t) \Vert \mathrm{Bernoulli}(1 - 1/M))$. -/
theorem arimotoCondEntropy_le_log_card_sub_binaryRenyiDiv
    [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (hcard : 2 ≤ Fintype.card ι) {α : ℝ} (hα : 1 ≤ α)
    (p : PMF ι) (κ : Kernel ι Y) [IsMarkovKernel κ] (gHat : Y → ι) :
    arimotoCondEntropy α p κ ≤
      Real.log (Fintype.card ι) -
        binaryRenyiDiv α (attackErrorProb p κ gHat) (1 - (Fintype.card ι : ℝ)⁻¹) := by
  classical
  rcases hα.eq_or_lt with rfl | hα_lt
  · have ht_mem : attackErrorProb p κ gHat ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨attackErrorProb_nonneg p κ gHat, attackErrorProb_le_one p κ gHat⟩
    rw [arimotoCondEntropy_one, log_card_sub_binaryRenyiDiv_one_eq hcard ht_mem]
    exact condEntropy_le_binEntropy_add_error_mul_log hcard p κ Measurable.of_discrete
  · set M : ℕ := Fintype.card ι
    set t : ℝ := attackErrorProb p κ gHat
    have hM_real : (2 : ℝ) ≤ M := Nat.ofNat_le_cast.mpr hcard
    have hM1_pos : 0 < (M : ℝ) - 1 := by linarith
    have hα_pos : 0 < α := zero_lt_one.trans hα_lt
    have hα1_pos : 0 < α - 1 := sub_pos.2 hα_lt
    have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨attackErrorProb_nonneg p κ gHat, attackErrorProb_le_one p κ gHat⟩
    have h1t_eq : 1 - t = attackSuccessProb p κ gHat :=
      (attackSuccessProb_eq_one_sub_attackErrorProb p κ Measurable.of_discrete).symm
    rw [log_card_sub_binaryRenyiDiv_eq hcard hα_lt ht_mem,
      arimotoCondEntropy_of_ne_one hα_lt.ne']
    set S : ℝ := (1 - t) ^ α + t ^ α * ((M : ℝ) - 1) ^ (1 - α)
    have hS_pos : 0 < S := by
      dsimp [S]
      rcases le_or_gt t 2⁻¹ with hle | _
      · exact add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos (by linarith) α)
          (mul_nonneg (Real.rpow_nonneg ht_mem.1 α) (Real.rpow_nonneg hM1_pos.le (1 - α)))
      · exact add_pos_of_nonneg_of_pos (Real.rpow_nonneg (sub_nonneg.2 ht_mem.2) α)
          (mul_pos (Real.rpow_pos_of_pos (by linarith) α) (Real.rpow_pos_of_pos hM1_pos (1 - α)))
    set β : ℝ := α / (α - 1)
    have hpq : α.HolderConjugate β := Real.HolderConjugate.conjExponent hα_lt
    set u : ℝ := (1 - t) ^ (α - 1)
    set v : ℝ := t ^ (α - 1) * ((M : ℝ) - 1) ^ (1 - α)
    have hu_nn : 0 ≤ u := Real.rpow_nonneg (sub_nonneg.2 ht_mem.2) (α - 1)
    have hv_nn : 0 ≤ v :=
      mul_nonneg (Real.rpow_nonneg ht_mem.1 (α - 1)) (Real.rpow_nonneg hM1_pos.le (1 - α))
    have hu_pow : u ^ β = (1 - t) ^ α := by
      dsimp [u, β]; rw [← Real.rpow_mul (sub_nonneg.2 ht_mem.2), mul_div_cancel₀ _ hα1_pos.ne']
    have hv_pow : ((M : ℝ) - 1) * v ^ β = t ^ α * ((M : ℝ) - 1) ^ (1 - α) := by
      dsimp [v, β]
      rw [Real.mul_rpow (Real.rpow_nonneg ht_mem.1 (α - 1)) (Real.rpow_nonneg hM1_pos.le (1 - α)),
        ← Real.rpow_mul ht_mem.1, mul_div_cancel₀ _ hα1_pos.ne', ← Real.rpow_mul hM1_pos.le,
        show (1 - α) * (α / (α - 1)) = -α by have := hα1_pos.ne'; field_simp; ring,
        ← mul_left_comm (t ^ α), ← Real.rpow_one_add' hM1_pos.le (by linarith)]
      ring_nf
    have hcard_erase : ∀ y : Y,
        ((Finset.univ.erase (gHat y) : Finset ι).card : ℝ) = (M : ℝ) - 1 := fun y ↦ by
      rw [Finset.card_erase_of_mem (Finset.mem_univ (gHat y)), Finset.card_univ,
        Nat.cast_sub (by omega), Nat.cast_one]
    have hHolder_y : ∀ y : Y, ((p (gHat y)).toReal * (κ (gHat y) {y}).toReal) * u +
          (∑ x ∈ Finset.univ.erase (gHat y), (p x).toReal * (κ x {y}).toReal) * v ≤
          (∑ x : ι, ((p x).toReal * (κ x {y}).toReal) ^ α) ^ α⁻¹ * S ^ β⁻¹ := fun y ↦ by
      let f : ι → ℝ := fun x ↦ (p x).toReal * (κ x {y}).toReal
      let g : ι → ℝ := fun x ↦ if x = gHat y then u else v
      have hfg : ∑ x : ι, f x * g x =
          f (gHat y) * u + (∑ x ∈ Finset.univ.erase (gHat y), f x) * v := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (gHat y))]
        simp only [g, ↓reduceIte, Finset.sum_mul]; congr 1
        exact Finset.sum_congr rfl fun x hx ↦ by simp [Finset.ne_of_mem_erase hx]
      have hgβ : ∑ x : ι, g x ^ β = S := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (gHat y))]
        have herase0 : ∑ x ∈ Finset.univ.erase (gHat y), g x ^ β =
            ∑ _ ∈ Finset.univ.erase (gHat y), v ^ β :=
          Finset.sum_congr rfl fun x hx ↦ by simp [g, Finset.ne_of_mem_erase hx]
        have herase : ∑ x ∈ Finset.univ.erase (gHat y), g x ^ β = ((M : ℝ) - 1) * v ^ β := by
          rw [herase0, Finset.sum_const, nsmul_eq_mul, hcard_erase y]
        simp only [g, ↓reduceIte, herase, hu_pow, hv_pow, S]
      have hH := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ hpq (f := f) (g := g)
        (fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        (fun x _ ↦ by dsimp [g]; split_ifs <;> assumption)
      simpa only [hfg, hgβ, one_div, f] using hH
    have hsum_y := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) ↦ hHolder_y y
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul,
      ← attackSuccessProb_eq_sum p κ gHat, ← attackErrorProb_eq_sum p κ gHat, ← h1t_eq] at hsum_y
    have hlhs_eq : (1 - t) * u + t * v = S := by
      dsimp [u, v, S]
      have h1 : (1 - t) * (1 - t) ^ (α - 1) = (1 - t) ^ α := by
        rcases (sub_nonneg.2 ht_mem.2).eq_or_lt with h0 | hpos
        · simp [← h0, Real.zero_rpow hα_pos.ne']
        · nth_rw 1 [← Real.rpow_one (1 - t)]; rw [← Real.rpow_add hpos, add_sub_cancel]
      have h2 : t * (t ^ (α - 1) * ((M : ℝ) - 1) ^ (1 - α)) =
          t ^ α * ((M : ℝ) - 1) ^ (1 - α) := by
        rw [← mul_assoc]; congr 1
        rcases ht_mem.1.eq_or_lt with h0 | hpos
        · simp [← h0, Real.zero_rpow hα_pos.ne']
        · nth_rw 1 [← Real.rpow_one t]; rw [← Real.rpow_add hpos, add_sub_cancel]
      rw [h1, h2]
    rw [hlhs_eq] at hsum_y
    have hS_split : S = S ^ α⁻¹ * S ^ β⁻¹ := by
      rw [← Real.rpow_add hS_pos, hpq.inv_add_inv_eq_one, Real.rpow_one]
    have hpart_ge : S ^ α⁻¹ ≤
        ∑ y : Y, (∑ x : ι, ((p x).toReal * (κ x {y}).toReal) ^ α) ^ α⁻¹ :=
      le_of_mul_le_mul_right (hS_split ▸ hsum_y) (Real.rpow_pos_of_pos hS_pos β⁻¹)
    exact mul_le_mul_of_nonpos_left
      (Real.log_le_log (Real.rpow_pos_of_pos hS_pos α⁻¹) hpart_ge)
      (div_nonpos_of_nonneg_of_nonpos hα_pos.le (sub_nonpos.2 hα_lt.le))

/-- **Sason–Verdú Generalized Fano Inequality in canonical `InformationTheory.renyiDiv` form
(Appendix A.1, Eq. 17)**: on finite discrete input and output spaces with $M = |\iota| \ge 2$ and
Rényi order $\alpha \ge 1$, for any prior $p : \mathrm{PMF}\,\iota$, any Markov mechanism kernel
$\kappa : \iota \leadsto Y$, and any estimator $\hat{g} : Y \to \iota$ with error probability
$t = \mathbb{P}(\hat{g}(h) \ne k)$,
$H_\alpha(X \mid Y) \le \log M - D_\alpha(\mathrm{Bernoulli}(t) \Vert \mathrm{Bernoulli}(1 - 1/M))$,
expressed directly via `InformationTheory.renyiDiv` on `ProbabilityTheory.bernoulliMeasure`. -/
theorem arimotoCondEntropy_le_log_card_sub_renyiDiv_bernoulli
    [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (hcard : 2 ≤ Fintype.card ι) {α : ℝ} (hα : 1 ≤ α)
    (p : PMF ι) (κ : Kernel ι Y) [IsMarkovKernel κ] (gHat : Y → ι) :
    arimotoCondEntropy α p κ ≤
      Real.log (Fintype.card ι) -
        (InformationTheory.renyiDiv (ENNReal.ofReal α)
          (ProbabilityTheory.bernoulliMeasure true false
            ⟨attackErrorProb p κ gHat, attackErrorProb_nonneg p κ gHat,
              attackErrorProb_le_one p κ gHat⟩)
          (ProbabilityTheory.bernoulliMeasure true false
            ⟨1 - (Fintype.card ι : ℝ)⁻¹,
              sub_nonneg.2 (inv_le_one_of_one_le₀
                (Nat.one_le_cast.2 (Nat.le_trans (by decide) hcard))),
              sub_le_self 1 (inv_nonneg.2 (Nat.cast_nonneg _))⟩)).toReal := by
  have ht : attackErrorProb p κ gHat ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨attackErrorProb_nonneg p κ gHat, attackErrorProb_le_one p κ gHat⟩
  have hq : 1 - (Fintype.card ι : ℝ)⁻¹ ∈ Set.Ioo (0 : ℝ) 1 :=
    one_sub_inv_mem_Ioo_of_two_le hcard
  rw [← binaryRenyiDiv_eq_toReal_renyiDiv_bernoulli hα ht hq]
  exact arimotoCondEntropy_le_log_card_sub_binaryRenyiDiv hcard hα p κ gHat

end GeneralizedFanoInequality

/-! ### Data Processing Inequality for Sibson and Arimoto Mutual Information -/

section MutualInformationDataProcessing

/-- **Data processing inequality for Sibson mutual information at the $\alpha$-escort prior**:
for any finite discrete input space $\iota$, arbitrary measurable spaces $Y$ and $W$ (discrete or
continuous), order $\alpha > 0$, prior $p : \mathrm{PMF}\,\iota$, and Markov kernels
$\kappa : \iota \leadsto Y$ and $\eta : Y \leadsto W$,
$I_\alpha(X_\alpha, \eta \circ_k \kappa) \le I_\alpha(X_\alpha, \kappa)$. -/
theorem sibsonMutualInfo_escort_comp_le {ι Y W : Type*}
    [Fintype ι] [MeasurableSpace ι] [MeasurableSpace Y] [MeasurableSpace W]
    {α : ℝ} (hα : 0 < α) (p : PMF ι) (κ : Kernel ι Y) [IsMarkovKernel κ]
    (η : Kernel Y W) [IsMarkovKernel η] :
    InformationTheory.sibsonMutualInfo (ENNReal.ofReal α) (escortPMF α hα p).toMeasure
        (η ∘ₖ κ) ≤
      InformationTheory.sibsonMutualInfo (ENNReal.ofReal α) (escortPMF α hα p).toMeasure κ :=
  InformationTheory.sibsonMutualInfo_comp_right_le (ENNReal.ofReal α)
    (escortPMF α hα p).toMeasure κ η

/-- **Data processing inequality for Arimoto mutual information**: on finite discrete spaces,
post-processing a Markov mechanism kernel $\kappa : \iota \leadsto Y$ by a Markov kernel
$\eta : Y \leadsto W$ cannot increase Arimoto mutual information
$I_\alpha(X; \eta(Y)) \le I_\alpha(X; Y)$ for any $\alpha > 0$. -/
theorem arimotoMutualInfo_comp_le {ι Y W : Type*}
    [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W]
    {α : ℝ} (hα : 0 < α) (p : PMF ι) (κ : Kernel ι Y) [IsMarkovKernel κ]
    (η : Kernel Y W) [IsMarkovKernel η] :
    arimotoMutualInfo α p (η ∘ₖ κ) ≤ arimotoMutualInfo α p κ := by
  rw [arimotoMutualInfo_eq_toReal_sibsonMutualInfo hα p (η ∘ₖ κ),
    arimotoMutualInfo_eq_toReal_sibsonMutualInfo hα p κ]
  have hfin : InformationTheory.sibsonMutualInfo (ENNReal.ofReal α)
      (escortPMF α hα p).toMeasure κ ≠ ∞ := by
    rw [← ofReal_arimotoMutualInfo_eq_sibsonMutualInfo hα p κ]
    exact ENNReal.ofReal_ne_top
  exact ENNReal.toReal_mono hfin (sibsonMutualInfo_escort_comp_le hα p κ η)

end MutualInformationDataProcessing

/-! ### Algorithm 2: Generalized Fano Advantage Bound for $\alpha \ge 1$ -/

section Algorithm2

variable {ι Y : Type*}

/-- **Algorithm 2 generalized Fano constraint function
(, `sections/appendix.tex:61`)**:
$f_\mu(t) = H_\alpha(\mathbf{p}) - \mu - \log M +
D_\alpha(\mathrm{Bernoulli}(t) \Vert \mathrm{Bernoulli}(1 - 1/M))$
(formalized with parameter `ε`). -/
noncomputable def genFanoEpsFunc (α hRenyi ε : ℝ) (M : ℕ) (t : ℝ) : ℝ :=
  hRenyi - ε - Real.log (M : ℝ) + binaryRenyiDiv α t (1 - (M : ℝ)⁻¹)

/-- Definitional unfolding of `genFanoEpsFunc`. -/
lemma genFanoEpsFunc_def (α hRenyi ε : ℝ) (M : ℕ) (t : ℝ) :
    genFanoEpsFunc α hRenyi ε M t =
      hRenyi - ε - Real.log (M : ℝ) + binaryRenyiDiv α t (1 - (M : ℝ)⁻¹) := by rfl

/-- At order $\alpha = 1$ with $M \ge 2$ and $t \in [0, 1]$, `genFanoEpsFunc 1 hPrior ε M t`
coincides with the Algorithm 1 Fano constraint function `fanoEpsFunc hPrior ε M t`. -/
theorem genFanoEpsFunc_one_eq_fanoEpsFunc (hPrior ε : ℝ) {M : ℕ} (hM : 2 ≤ M) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    genFanoEpsFunc 1 hPrior ε M t = fanoEpsFunc hPrior ε M t := by
  have h := log_card_sub_binaryRenyiDiv_one_eq hM ht
  rw [genFanoEpsFunc_def, fanoEpsFunc_def]
  linarith

/-- **Generalized Fano constraint $f_{\alpha,\epsilon}(t) \le 0$ on the adversary's error
probability**: on finite discrete input and output spaces with $|\iota| \ge 2$ and $\alpha \ge 1$,
if the Arimoto mutual information satisfies $I_\alpha(X; Y) \le \epsilon$, then the error
probability $t = \mathbb{P}(\hat{g}(h) \ne k)$ of any estimator $\hat{g} : Y \to \iota$ satisfies
$f_{\alpha,\epsilon}(t) \le 0$. -/
theorem genFanoEpsFunc_attackErrorProb_nonpos
    [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (hcard : 2 ≤ Fintype.card ι) {α ε : ℝ} (hα : 1 ≤ α)
    (p : PMF ι) (κ : Kernel ι Y) [IsMarkovKernel κ]
    (hMI : arimotoMutualInfo α p κ ≤ ε) (gHat : Y → ι) :
    genFanoEpsFunc α (renyiEntropyReal α p) ε (Fintype.card ι) (attackErrorProb p κ gHat) ≤ 0 := by
  have hgf := arimotoCondEntropy_le_log_card_sub_binaryRenyiDiv hcard hα p κ gHat
  rw [arimotoMutualInfo_def] at hMI; rw [genFanoEpsFunc_def]; linarith

/-- **Generalized Fano constraint $f_{\alpha,\epsilon}(t) \le 0$ on arbitrary measurable output
spaces**: for any measurable space $Y$ (discrete or continuous), $|\iota| \ge 2$, $\alpha \ge 1$,
$\epsilon \ge 0$, if $I_\alpha(X_\alpha, \kappa) \le \epsilon$, then any measurable estimator
$\hat{g} : Y \to \iota$ has error probability $t = \mathbb{P}(\hat{g}(h) \ne k)$ satisfying
$f_{\alpha,\epsilon}(t) \le 0$. -/
theorem genFanoEpsFunc_attackErrorProb_nonpos_of_sibson
    [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] [MeasurableSpace Y]
    (hcard : 2 ≤ Fintype.card ι) {α ε : ℝ} (hα : 1 ≤ α) (hε : 0 ≤ ε)
    (p : PMF ι) (κ : Kernel ι Y) [IsMarkovKernel κ]
    (hMI : InformationTheory.sibsonMutualInfo (ENNReal.ofReal α)
      (escortPMF α (zero_lt_one.trans_le hα) p).toMeasure κ ≤ ENNReal.ofReal ε)
    {gHat : Y → ι} (hg : Measurable gHat) :
    genFanoEpsFunc α (renyiEntropyReal α p) ε (Fintype.card ι) (attackErrorProb p κ gHat) ≤ 0 := by
  have hα_pos : 0 < α := zero_lt_one.trans_le hα
  let κHat : Kernel ι ι := Kernel.deterministic gHat hg ∘ₖ κ
  have hMI_hat : arimotoMutualInfo α p κHat ≤ ε := by
    refine (ENNReal.ofReal_le_ofReal_iff hε).1 ?_
    rw [ofReal_arimotoMutualInfo_eq_sibsonMutualInfo hα_pos p κHat]
    exact (sibsonMutualInfo_escort_comp_le hα_pos p κ (Kernel.deterministic gHat hg)).trans hMI
  have herr_eq : attackErrorProb p κHat id = attackErrorProb p κ gHat :=
    (randAttackErrorProb_eq_attackErrorProb_id p κ
      (Kernel.deterministic gHat hg)).symm.trans (randAttackErrorProb_deterministic p κ hg)
  rw [← herr_eq]
  exact genFanoEpsFunc_attackErrorProb_nonpos hcard hα p κHat hMI_hat id

/-- Evaluation of $f_{\alpha,\epsilon}(t)$ at $t = 0$ for $\alpha \ge 1$ and $M \ge 2$:
$f_{\alpha,\epsilon}(0) = H_\alpha(\mathbf{p}) - \epsilon$. -/
@[simp, grind =]
theorem genFanoEpsFunc_zero {α : ℝ} (hα : 1 ≤ α) (hRenyi ε : ℝ) {M : ℕ} (hM : 2 ≤ M) :
    genFanoEpsFunc α hRenyi ε M 0 = hRenyi - ε := by
  rw [genFanoEpsFunc_def, binaryRenyiDiv_zero_one_sub_inv hα hM]; ring

/-- Evaluation of $f_{\alpha,\epsilon}(t)$ at $t = 1 - 1/M$ for $M \ge 2$:
$f_{\alpha,\epsilon}(1 - 1/M) = H_\alpha(\mathbf{p}) - \epsilon - \log M$. -/
@[simp, grind =]
theorem genFanoEpsFunc_one_sub_inv (α hRenyi ε : ℝ) {M : ℕ} (hM : 2 ≤ M) :
    genFanoEpsFunc α hRenyi ε M (1 - (M : ℝ)⁻¹) = hRenyi - ε - Real.log (M : ℝ) := by
  rw [genFanoEpsFunc_def, binaryRenyiDiv_self α (one_sub_inv_mem_Ioo_of_two_le hM), add_zero]

/-- For any prior $p : \mathrm{PMF}\,\iota$ with $|\iota| \ge 2$, $\alpha \ge 1$, and
$\epsilon \ge 0$, $f_{\alpha,\epsilon}(1 - 1/|\iota|) \le 0$. -/
theorem genFanoEpsFunc_one_sub_inv_nonpos [Fintype ι] (hcard : 2 ≤ Fintype.card ι)
    {α ε : ℝ} (hα : 1 ≤ α) (hε : 0 ≤ ε) (p : PMF ι) :
    genFanoEpsFunc α (renyiEntropyReal α p) ε (Fintype.card ι)
      (1 - (Fintype.card ι : ℝ)⁻¹) ≤ 0 := by
  rw [genFanoEpsFunc_one_sub_inv _ _ _ hcard]
  linarith [renyiEntropyReal_le_log_card (zero_lt_one.trans_le hα) p]

/-- Strict decreasing property of `genFanoEpsFunc α hRenyi ε M` on $[0, 1 - 1/M]$ for
$\alpha \ge 1$ and $M \ge 2$. -/
theorem strictAntiOn_genFanoEpsFunc {α : ℝ} (hα : 1 ≤ α) (hRenyi ε : ℝ) {M : ℕ} (hM : 2 ≤ M) :
    StrictAntiOn (genFanoEpsFunc α hRenyi ε M) (Set.Icc 0 (1 - (M : ℝ)⁻¹)) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  rw [genFanoEpsFunc_def, genFanoEpsFunc_def]
  have h := strictAntiOn_binaryRenyiDiv hα (one_sub_inv_mem_Ioo_of_two_le hM) ht₁ ht₂ hlt
  linarith

/-- Continuity of `genFanoEpsFunc α hRenyi ε M` on $[0, 1]$ for $\alpha \ge 1$ and $M \ge 2$. -/
theorem continuousOn_genFanoEpsFunc {α : ℝ} (hα : 1 ≤ α) (hRenyi ε : ℝ) {M : ℕ} (hM : 2 ≤ M) :
    ContinuousOn (genFanoEpsFunc α hRenyi ε M) (Set.Icc 0 1) :=
  continuousOn_const.add (continuousOn_binaryRenyiDiv hα (one_sub_inv_mem_Ioo_of_two_le hM))

/-- **Generalized Fano minimum feasible error probability**
$t_\alpha^* = \inf \{t \in [0, 1 - 1/M] \mid f_{\alpha,\epsilon}(t) \le 0\}$ from Algorithm 2. -/
noncomputable def genFanoMinError (α hRenyi ε : ℝ) (M : ℕ) : ℝ :=
  sInf {t ∈ Set.Icc (0 : ℝ) (1 - (M : ℝ)⁻¹) | genFanoEpsFunc α hRenyi ε M t ≤ 0}

/-- Definitional unfolding of `genFanoMinError`. -/
lemma genFanoMinError_def (α hRenyi ε : ℝ) (M : ℕ) :
    genFanoMinError α hRenyi ε M =
      sInf {t ∈ Set.Icc (0 : ℝ) (1 - (M : ℝ)⁻¹) | genFanoEpsFunc α hRenyi ε M t ≤ 0} := by rfl

/-- At order $\alpha = 1$ with $M \ge 2$, `genFanoMinError 1 hPrior ε M` coincides with the
Algorithm 1 minimum feasible error `fanoMinError hPrior ε M`. -/
theorem genFanoMinError_one_eq_fanoMinError (hPrior ε : ℝ) {M : ℕ} (hM : 2 ≤ M) :
    genFanoMinError 1 hPrior ε M = fanoMinError hPrior ε M := by
  rw [genFanoMinError_def, fanoMinError_def]
  congr 1; ext t
  refine and_congr_right fun ht ↦ ?_
  have ht01 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans (one_sub_inv_mem_Ioo_of_two_le hM).2.le⟩
  rw [genFanoEpsFunc_one_eq_fanoEpsFunc hPrior ε hM ht01]

private lemma genFanoFeasibleSet_isClosed {α : ℝ} (hα : 1 ≤ α) (hRenyi ε : ℝ) {M : ℕ}
    (hM : 2 ≤ M) :
    IsClosed {t ∈ Set.Icc (0 : ℝ) (1 - (M : ℝ)⁻¹) | genFanoEpsFunc α hRenyi ε M t ≤ 0} := by
  have hq : 1 - (M : ℝ)⁻¹ ∈ Set.Ioo (0 : ℝ) 1 := one_sub_inv_mem_Ioo_of_two_le hM
  let g : ℝ → ℝ := fun t ↦ genFanoEpsFunc α hRenyi ε M (max 0 (min 1 t))
  have hclamp_mem : ∀ t : ℝ, max 0 (min 1 t) ∈ Set.Icc (0 : ℝ) 1 := fun t ↦
    ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 t)⟩
  have hclamp : Continuous fun t : ℝ ↦ max (0 : ℝ) (min 1 t) :=
    continuous_const.max (continuous_const.min continuous_id)
  have hg_cont : Continuous g := continuousOn_univ.1
    ((continuousOn_genFanoEpsFunc hα hRenyi ε hM).comp hclamp.continuousOn fun t _ ↦ hclamp_mem t)
  have hset_eq : {t ∈ Set.Icc (0 : ℝ) (1 - (M : ℝ)⁻¹) | genFanoEpsFunc α hRenyi ε M t ≤ 0} =
      Set.Icc (0 : ℝ) (1 - (M : ℝ)⁻¹) ∩ {t : ℝ | g t ≤ 0} := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_ofPred_eq, and_congr_right_iff]
    rintro ⟨ht0, ht1⟩
    have hmin : min 1 t = t := min_eq_right (ht1.trans hq.2.le)
    have hmax : max 0 (min 1 t) = t := by rw [hmin, max_eq_right ht0]
    simp [g, hmax]
  rw [hset_eq]; exact isClosed_Icc.inter (isClosed_le hg_cont continuous_const)

private lemma genFanoFeasibleSet_bddBelow (α hRenyi ε : ℝ) (M : ℕ) :
    BddBelow {t ∈ Set.Icc (0 : ℝ) (1 - (M : ℝ)⁻¹) | genFanoEpsFunc α hRenyi ε M t ≤ 0} :=
  ⟨0, fun _ ht ↦ ht.1.1⟩

private lemma genFanoMinError_mem_feasibleSet {α hRenyi ε : ℝ} {M : ℕ} (hα : 1 ≤ α) (hM : 2 ≤ M)
    (hbound : hRenyi - ε ≤ Real.log (M : ℝ)) :
    genFanoMinError α hRenyi ε M ∈
      {t ∈ Set.Icc (0 : ℝ) (1 - (M : ℝ)⁻¹) | genFanoEpsFunc α hRenyi ε M t ≤ 0} :=
  (genFanoFeasibleSet_isClosed hα hRenyi ε hM).csInf_mem
    ⟨1 - (M : ℝ)⁻¹, ⟨one_sub_inv_nonneg_of_two_le hM, le_rfl⟩, by
      rw [genFanoEpsFunc_one_sub_inv α hRenyi ε hM]; linarith⟩
    (genFanoFeasibleSet_bddBelow α hRenyi ε M)

/-- For $\alpha \ge 1$, $M \ge 2$, and $H_\alpha - \epsilon \le \log M$,
`genFanoMinError α hRenyi ε M` lies in $[0, 1 - 1/M]$. -/
theorem genFanoMinError_mem_Icc {α hRenyi ε : ℝ} {M : ℕ} (hα : 1 ≤ α) (hM : 2 ≤ M)
    (hbound : hRenyi - ε ≤ Real.log (M : ℝ)) :
    genFanoMinError α hRenyi ε M ∈ Set.Icc (0 : ℝ) (1 - (M : ℝ)⁻¹) :=
  (genFanoMinError_mem_feasibleSet hα hM hbound).1

/-- For $\alpha \ge 1$, $M \ge 2$, and $H_\alpha - \epsilon \le \log M$,
`genFanoMinError α hRenyi ε M` satisfies $f_{\alpha,\epsilon}(t_\alpha^*) \le 0$. -/
theorem genFanoEpsFunc_genFanoMinError_nonpos {α hRenyi ε : ℝ} {M : ℕ} (hα : 1 ≤ α) (hM : 2 ≤ M)
    (hbound : hRenyi - ε ≤ Real.log (M : ℝ)) :
    genFanoEpsFunc α hRenyi ε M (genFanoMinError α hRenyi ε M) ≤ 0 :=
  (genFanoMinError_mem_feasibleSet hα hM hbound).2

/-- When $H_\alpha \le \epsilon$, $\alpha \ge 1$, and $M \ge 2$, $t_\alpha^* = 0$. -/
theorem genFanoMinError_eq_zero_of_le {α hRenyi ε : ℝ} {M : ℕ} (hα : 1 ≤ α) (hM : 2 ≤ M)
    (hle : hRenyi ≤ ε) : genFanoMinError α hRenyi ε M = 0 := by
  have hlog : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M))
  refine le_antisymm ?_ (genFanoMinError_mem_Icc hα hM (by linarith)).1
  exact csInf_le (genFanoFeasibleSet_bddBelow α hRenyi ε M)
    ⟨⟨le_rfl, one_sub_inv_nonneg_of_two_le hM⟩, by rw [genFanoEpsFunc_zero hα _ _ hM]; linarith⟩

/-- **Exact root characterization**: for $\alpha \ge 1$, $M \ge 2$, and
$\epsilon \le H_\alpha \le \epsilon + \log M$, `genFanoMinError` satisfies
$f_{\alpha,\epsilon}(t_\alpha^*) = 0$. -/
theorem genFanoEpsFunc_genFanoMinError_eq_zero {α hRenyi ε : ℝ} {M : ℕ}
    (hα : 1 ≤ α) (hM : 2 ≤ M) (hε : ε ≤ hRenyi) (hbound : hRenyi - ε ≤ Real.log (M : ℝ)) :
    genFanoEpsFunc α hRenyi ε M (genFanoMinError α hRenyi ε M) = 0 := by
  have hle := genFanoEpsFunc_genFanoMinError_nonpos hα hM hbound
  have hmem := genFanoMinError_mem_Icc hα hM hbound
  have h0 : 0 ≤ genFanoEpsFunc α hRenyi ε M 0 := by rw [genFanoEpsFunc_zero hα _ _ hM]; linarith
  have hcont : ContinuousOn (genFanoEpsFunc α hRenyi ε M)
      (Set.Icc 0 (genFanoMinError α hRenyi ε M)) :=
    (continuousOn_genFanoEpsFunc hα hRenyi ε hM).mono
      (Set.Icc_subset_Icc_right (hmem.2.trans (one_sub_inv_mem_Ioo_of_two_le hM).2.le))
  obtain ⟨t, ht_mem, ht_eq⟩ := intermediate_value_Icc' hmem.1 hcont ⟨hle, h0⟩
  have hmin_le : genFanoMinError α hRenyi ε M ≤ t := csInf_le
    (genFanoFeasibleSet_bddBelow α hRenyi ε M) ⟨⟨ht_mem.1, ht_mem.2.trans hmem.2⟩, ht_eq.le⟩
  rwa [← le_antisymm ht_mem.2 hmin_le]

/-- When $\alpha \ge 1$, $M \ge 2$, and $\epsilon < H_\alpha \le \epsilon + \log M$,
$0 < t_\alpha^*$. -/
theorem genFanoMinError_pos {α hRenyi ε : ℝ} {M : ℕ} (hα : 1 ≤ α) (hM : 2 ≤ M)
    (hε : ε < hRenyi) (hbound : hRenyi - ε ≤ Real.log (M : ℝ)) :
    0 < genFanoMinError α hRenyi ε M := by
  refine lt_of_le_of_ne (genFanoMinError_mem_Icc hα hM hbound).1 (Ne.symm fun h0 ↦ ?_)
  have hnonpos := genFanoEpsFunc_genFanoMinError_nonpos hα hM hbound
  rw [h0, genFanoEpsFunc_zero hα _ _ hM] at hnonpos; linarith

/-- Optimality of `genFanoMinError` over $[0, 1]$: for $\alpha \ge 1$, $M \ge 2$,
$H_\alpha - \epsilon \le \log M$, and any $t \in [0, 1]$ with $f_{\alpha,\epsilon}(t) \le 0$,
`genFanoMinError α hRenyi ε M ≤ t`. -/
theorem genFanoMinError_le_of_genFanoEpsFunc_nonpos {α hRenyi ε : ℝ} {M : ℕ}
    (hα : 1 ≤ α) (hM : 2 ≤ M) (hbound : hRenyi - ε ≤ Real.log (M : ℝ))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (hf : genFanoEpsFunc α hRenyi ε M t ≤ 0) :
    genFanoMinError α hRenyi ε M ≤ t := by
  rcases le_or_gt t (1 - (M : ℝ)⁻¹) with hle | hgt
  · exact csInf_le (genFanoFeasibleSet_bddBelow α hRenyi ε M) ⟨⟨ht.1, hle⟩, hf⟩
  · exact (genFanoMinError_mem_Icc hα hM hbound).2.trans hgt.le

/-- **Algorithm 2 bisection nonpositivity characterization** on $[0, 1 - 1/M]$:
$f_{\alpha,\epsilon}(t) \le 0 \iff t_\alpha^* \le t$. -/
theorem genFanoEpsFunc_le_zero_iff_genFanoMinError_le {α hRenyi ε : ℝ} {M : ℕ}
    (hα : 1 ≤ α) (hM : 2 ≤ M) (hbound : hRenyi - ε ≤ Real.log (M : ℝ))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (1 - (M : ℝ)⁻¹)) :
    genFanoEpsFunc α hRenyi ε M t ≤ 0 ↔ genFanoMinError α hRenyi ε M ≤ t :=
  ⟨fun hle ↦ csInf_le (genFanoFeasibleSet_bddBelow α hRenyi ε M) ⟨ht, hle⟩, fun hmin ↦
    ((strictAntiOn_genFanoEpsFunc hα hRenyi ε hM).antitoneOn
      (genFanoMinError_mem_Icc hα hM hbound) ht hmin).trans
      (genFanoEpsFunc_genFanoMinError_nonpos hα hM hbound)⟩

/-- **Algorithm 2 bisection positivity characterization** on $[0, 1 - 1/M]$:
$0 < f_{\alpha,\epsilon}(t) \iff t < t_\alpha^*$. -/
theorem zero_lt_genFanoEpsFunc_iff_lt_genFanoMinError {α hRenyi ε : ℝ} {M : ℕ}
    (hα : 1 ≤ α) (hM : 2 ≤ M) (hbound : hRenyi - ε ≤ Real.log (M : ℝ))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (1 - (M : ℝ)⁻¹)) :
    0 < genFanoEpsFunc α hRenyi ε M t ↔ t < genFanoMinError α hRenyi ε M := by
  rw [← not_le, ← not_le, genFanoEpsFunc_le_zero_iff_genFanoMinError_le hα hM hbound ht]

/-- **Equivalence between searching on $[0, 1 - 1/M]$ and minimizing over $[0, 1]$** for
$\alpha \ge 1$, $M \ge 2$, and $H_\alpha - \epsilon \le \log M$. -/
theorem genFanoMinError_eq_sInf_Icc_zero_one {α hRenyi ε : ℝ} {M : ℕ}
    (hα : 1 ≤ α) (hM : 2 ≤ M) (hbound : hRenyi - ε ≤ Real.log (M : ℝ)) :
    genFanoMinError α hRenyi ε M =
      sInf {t ∈ Set.Icc (0 : ℝ) 1 | genFanoEpsFunc α hRenyi ε M t ≤ 0} := by
  have hM_pos : (0 : ℝ) ≤ (M : ℝ)⁻¹ := by positivity
  have hsub : 1 - (M : ℝ)⁻¹ ≤ 1 := by linarith
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨1 - (M : ℝ)⁻¹, ⟨one_sub_inv_nonneg_of_two_le hM, hsub⟩, ?_⟩
      fun t ht ↦ genFanoMinError_le_of_genFanoEpsFunc_nonpos hα hM hbound ht.1 ht.2
    rw [genFanoEpsFunc_one_sub_inv α hRenyi ε hM]; linarith
  · exact csInf_le ⟨0, fun _ ht ↦ ht.1.1⟩ ⟨⟨(genFanoMinError_mem_Icc hα hM hbound).1,
      (genFanoMinError_mem_Icc hα hM hbound).2.trans hsub⟩,
      genFanoEpsFunc_genFanoMinError_nonpos hα hM hbound⟩

/-- **Algorithm 2 binary search (,
`sections/appendix.tex:63`)**: iterates $n$ bisection steps on $[0, 1 - 1/M]$ around $t_\alpha^*$
using `genFanoEpsFunc α hRenyi ε M m ≤ 0`. -/
noncomputable def genFanoBisect (α hRenyi ε : ℝ) (M n : ℕ) : ℝ × ℝ :=
  Nat.rec (0, 1 - (M : ℝ)⁻¹) (fun _ ab ↦ let m := (ab.1 + ab.2) / 2
    if genFanoEpsFunc α hRenyi ε M m ≤ 0 then (ab.1, m) else (m, ab.2)) n

/-- Definitional unfolding of `genFanoBisect`. -/
lemma genFanoBisect_def (α hRenyi ε : ℝ) (M n : ℕ) :
    genFanoBisect α hRenyi ε M n = Nat.rec (0, 1 - (M : ℝ)⁻¹)
      (fun _ ab ↦ let m := (ab.1 + ab.2) / 2
        if genFanoEpsFunc α hRenyi ε M m ≤ 0 then (ab.1, m) else (m, ab.2)) n := by rfl

/-- Initial interval of `genFanoBisect` at $n = 0$ is $[0, 1 - 1/M]$. -/
@[simp, grind =]
lemma genFanoBisect_zero (α hRenyi ε : ℝ) (M : ℕ) :
    genFanoBisect α hRenyi ε M 0 = (0, 1 - (M : ℝ)⁻¹) := by rfl

/-- One-step recurrence of `genFanoBisect`. -/
lemma genFanoBisect_succ (α hRenyi ε : ℝ) (M n : ℕ) :
    genFanoBisect α hRenyi ε M (n + 1) = let ab := genFanoBisect α hRenyi ε M n
      let m := (ab.1 + ab.2) / 2
      if genFanoEpsFunc α hRenyi ε M m ≤ 0 then (ab.1, m) else (m, ab.2) := by rfl

private lemma genFanoBisect_invariant_aux {α hRenyi ε : ℝ} {M : ℕ} (hα : 1 ≤ α) (hM : 2 ≤ M)
    (hbound : hRenyi - ε ≤ Real.log (M : ℝ)) (n : ℕ) :
    0 ≤ (genFanoBisect α hRenyi ε M n).1 ∧
      (genFanoBisect α hRenyi ε M n).1 ≤ genFanoMinError α hRenyi ε M ∧
      genFanoMinError α hRenyi ε M ≤ (genFanoBisect α hRenyi ε M n).2 ∧
      (genFanoBisect α hRenyi ε M n).2 ≤ 1 - (M : ℝ)⁻¹ ∧
      (genFanoBisect α hRenyi ε M n).2 - (genFanoBisect α hRenyi ε M n).1 =
        (1 - (M : ℝ)⁻¹) / 2 ^ n := by
  induction n with
  | zero =>
    have hmem := genFanoMinError_mem_Icc hα hM hbound
    rw [genFanoBisect_zero]
    exact ⟨le_rfl, hmem.1, hmem.2, le_rfl, by simp⟩
  | succ n ih =>
    obtain ⟨ha0, hat, htb, hb1, hlen⟩ := ih
    rw [genFanoBisect_succ]; dsimp only
    set a : ℝ := (genFanoBisect α hRenyi ε M n).1
    set b : ℝ := (genFanoBisect α hRenyi ε M n).2
    set m : ℝ := (a + b) / 2
    have hm_mem : m ∈ Set.Icc (0 : ℝ) (1 - (M : ℝ)⁻¹) :=
      ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
    split_ifs with hf
    · have htm := (genFanoEpsFunc_le_zero_iff_genFanoMinError_le hα hM hbound hm_mem).1 hf
      refine ⟨ha0, hat, htm, hm_mem.2, ?_⟩
      change m - a = (1 - (M : ℝ)⁻¹) / 2 ^ (n + 1)
      rw [show m - a = (b - a) / 2 by dsimp [m]; ring, hlen, pow_succ]; ring
    · have hmt := (zero_lt_genFanoEpsFunc_iff_lt_genFanoMinError hα hM hbound hm_mem).1
        (lt_of_not_ge hf)
      refine ⟨hm_mem.1, hmt.le, htb, hb1, ?_⟩
      change b - m = (1 - (M : ℝ)⁻¹) / 2 ^ (n + 1)
      rw [show b - m = (b - a) / 2 by dsimp [m]; ring, hlen, pow_succ]; ring

/-- **Loop invariant of Algorithm 2 binary search (`sections/appendix.tex:63`)**: for
$\alpha \ge 1$, $M \ge 2$, $H_\alpha - \epsilon \le \log M$, `genFanoBisect α hRenyi ε M n` encloses
`genFanoMinError` with width $(1 - 1/M) / 2^n$. -/
theorem genFanoBisect_invariant {α hRenyi ε : ℝ} {M : ℕ} (hα : 1 ≤ α) (hM : 2 ≤ M)
    (hbound : hRenyi - ε ≤ Real.log (M : ℝ)) (n : ℕ) :
    (genFanoBisect α hRenyi ε M n).1 ≤ genFanoMinError α hRenyi ε M ∧
      genFanoMinError α hRenyi ε M ≤ (genFanoBisect α hRenyi ε M n).2 ∧
      (genFanoBisect α hRenyi ε M n).2 - (genFanoBisect α hRenyi ε M n).1 =
        (1 - (M : ℝ)⁻¹) / 2 ^ n :=
  let h := genFanoBisect_invariant_aux hα hM hbound n
  ⟨h.2.1, h.2.2.1, h.2.2.2.2⟩

/-- **Exponential midpoint convergence of Algorithm 2 binary search (`sections/appendix.tex:63`)**:
after $n$ steps, the midpoint approximates `genFanoMinError α hRenyi ε M` within
$(1 - 1/M) / 2^{n + 1}$. -/
theorem abs_genFanoBisect_mid_sub_genFanoMinError_le {α hRenyi ε : ℝ} {M : ℕ} (hα : 1 ≤ α)
    (hM : 2 ≤ M) (hbound : hRenyi - ε ≤ Real.log (M : ℝ)) (n : ℕ) :
    |((genFanoBisect α hRenyi ε M n).1 + (genFanoBisect α hRenyi ε M n).2) / 2 -
        genFanoMinError α hRenyi ε M| ≤
      (1 - (M : ℝ)⁻¹) / 2 ^ (n + 1) := by
  obtain ⟨hat, htb, hlen⟩ := genFanoBisect_invariant hα hM hbound n
  rw [abs_le]
  have hhalf : ((genFanoBisect α hRenyi ε M n).2 - (genFanoBisect α hRenyi ε M n).1) / 2 =
      (1 - (M : ℝ)⁻¹) / 2 ^ (n + 1) := by rw [hlen, pow_succ]; ring
  constructor <;> linarith

/-- **Algorithm 2 generalized Fano advantage upper bound**
(, `sections/appendix.tex:52-67`) mapping order $\alpha$,
prior $p$, and bound $\mu$ (formalized with `ε`) to $1$ if $\epsilon \ge H_\alpha(p)$, and
$(1 - t_\alpha^* - p^*) / (1 - p^*)$ otherwise. -/
noncomputable def genFanoAdvantageBound [Fintype ι] [Nonempty ι] (α : ℝ) (p : PMF ι) (ε : ℝ) :
    ℝ :=
  if renyiEntropyReal α p ≤ ε then 1
  else advantageFromError (baselineSuccessProb p)
    (genFanoMinError α (renyiEntropyReal α p) ε (Fintype.card ι))

/-- Definitional unfolding of `genFanoAdvantageBound`. -/
lemma genFanoAdvantageBound_def [Fintype ι] [Nonempty ι] (α : ℝ) (p : PMF ι) (ε : ℝ) :
    genFanoAdvantageBound α p ε = if renyiEntropyReal α p ≤ ε then 1
      else advantageFromError (baselineSuccessProb p)
        (genFanoMinError α (renyiEntropyReal α p) ε (Fintype.card ι)) := by rfl

/-- When $\epsilon \ge H_\alpha(p)$, `genFanoAdvantageBound α p ε = 1`. -/
theorem genFanoAdvantageBound_of_le [Fintype ι] [Nonempty ι] {α : ℝ} {p : PMF ι} {ε : ℝ}
    (h : renyiEntropyReal α p ≤ ε) : genFanoAdvantageBound α p ε = 1 := by
  rw [genFanoAdvantageBound_def, ite_eq_left_iff.mpr fun hne ↦ absurd h hne]

/-- When $\epsilon < H_\alpha(p)$, `genFanoAdvantageBound α p ε` evaluates to
$(1 - t_\alpha^* - p^*) / (1 - p^*)$. -/
theorem genFanoAdvantageBound_of_lt [Fintype ι] [Nonempty ι] {α : ℝ} {p : PMF ι} {ε : ℝ}
    (h : ε < renyiEntropyReal α p) :
    genFanoAdvantageBound α p ε = advantageFromError (baselineSuccessProb p)
      (genFanoMinError α (renyiEntropyReal α p) ε (Fintype.card ι)) := by
  rw [genFanoAdvantageBound_def, ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.2 h)]

/-- Unconditional `advantageFromError` formula for `genFanoAdvantageBound α p ε` when
$|\iota| \ge 2$, $\alpha \ge 1$, and $p^* < 1$. -/
theorem genFanoAdvantageBound_eq_advantageFromError [Fintype ι] [Nonempty ι]
    (hcard : 2 ≤ Fintype.card ι) {α : ℝ} (hα : 1 ≤ α) (p : PMF ι) (ε : ℝ)
    (hp : baselineSuccessProb p < 1) :
    genFanoAdvantageBound α p ε = advantageFromError (baselineSuccessProb p)
      (genFanoMinError α (renyiEntropyReal α p) ε (Fintype.card ι)) := by
  rw [genFanoAdvantageBound_def]
  split_ifs with hle
  · rw [genFanoMinError_eq_zero_of_le hα hcard hle, advantageFromError_def, sub_zero,
      div_self (sub_pos.2 hp).ne']
  · rfl

/-- At order $\alpha = 1$ with $|\iota| \ge 2$, `genFanoAdvantageBound 1 p ε` coincides with the
Algorithm 1 Fano advantage bound `fanoAdvantageBound p ε`. -/
theorem genFanoAdvantageBound_one_eq_fanoAdvantageBound [Fintype ι] [Nonempty ι]
    (hcard : 2 ≤ Fintype.card ι) (p : PMF ι) (ε : ℝ) :
    genFanoAdvantageBound 1 p ε = fanoAdvantageBound p ε := by
  rw [genFanoAdvantageBound_def, fanoAdvantageBound_def, renyiEntropyReal_one,
    genFanoMinError_one_eq_fanoMinError _ ε hcard]

/-- **Main Generalized Fano Reconstruction Advantage Upper Bound (Algorithm 2)**: on finite discrete
spaces with $|\iota| \ge 2$, $\alpha \ge 1$, $p^* < 1$, and $I_\alpha(X; Y) \le \epsilon$, every
estimator $\hat{g} : Y \to \iota$ satisfies
$\mathrm{Adv}(p, \kappa, \hat{g}) \le \mathrm{genFanoAdvantageBound}(\alpha, p, \epsilon)$. -/
theorem attackAdvantage_le_genFanoAdvantageBound
    [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (hcard : 2 ≤ Fintype.card ι) {α ε : ℝ} (hα : 1 ≤ α)
    {p : PMF ι} (hp : baselineSuccessProb p < 1)
    (κ : Kernel ι Y) [IsMarkovKernel κ] (hMI : arimotoMutualInfo α p κ ≤ ε)
    (gHat : Y → ι) :
    attackAdvantage p κ gHat ≤ genFanoAdvantageBound α p ε := by
  rw [genFanoAdvantageBound_def]
  split_ifs with hle
  · exact attackAdvantage_le_one κ gHat hp
  · rw [attackAdvantage_eq_advantageFromError p κ Measurable.of_discrete]
    have hα_pos : 0 < α := zero_lt_one.trans_le hα
    have hbound : renyiEntropyReal α p - ε ≤ Real.log (Fintype.card ι) := by
      linarith [renyiEntropyReal_le_log_card hα_pos p, arimotoMutualInfo_nonneg hα_pos p κ]
    exact advantageFromError_anti hp (genFanoMinError_le_of_genFanoEpsFunc_nonpos hα hcard hbound
      ⟨attackErrorProb_nonneg p κ gHat, attackErrorProb_le_one p κ gHat⟩
      (genFanoEpsFunc_attackErrorProb_nonpos hcard hα p κ hMI gHat))

/-- **Main Generalized Fano Reconstruction Advantage Upper Bound for randomized adversaries
(Algorithm 2)**: on finite discrete spaces with $|\iota| \ge 2$, $\alpha \ge 1$, $p^* < 1$, and
$I_\alpha(X; Y) \le \epsilon$, every Markov decision kernel $\mathrm{adv} : Y \leadsto \iota$
satisfies $\mathrm{Adv}(p, \kappa, \mathrm{adv}) \le \mathrm{genFanoAdvantageBound}(\alpha, p,
\epsilon)$. -/
theorem randAttackAdvantage_le_genFanoAdvantageBound
    [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (hcard : 2 ≤ Fintype.card ι) {α ε : ℝ} (hα : 1 ≤ α)
    {p : PMF ι} (hp : baselineSuccessProb p < 1)
    (κ : Kernel ι Y) [IsMarkovKernel κ] (hMI : arimotoMutualInfo α p κ ≤ ε)
    (adv : Kernel Y ι) [IsMarkovKernel adv] :
    randAttackAdvantage p κ adv ≤ genFanoAdvantageBound α p ε := by
  rw [randAttackAdvantage_eq_attackAdvantage_id]
  exact attackAdvantage_le_genFanoAdvantageBound hcard hα hp (adv ∘ₖ κ)
    ((arimotoMutualInfo_comp_le (zero_lt_one.trans_le hα) p κ adv).trans hMI) id

/-- **Generalized Fano Reconstruction Advantage Upper Bound on arbitrary measurable output spaces
(Algorithm 2)**: for any measurable space $Y$ (discrete or continuous), $|\iota| \ge 2$,
$\alpha \ge 1$, $\epsilon \ge 0$, $p^* < 1$, and $I_\alpha(X_\alpha, \kappa) \le \epsilon$, every
measurable estimator $\hat{g} : Y \to \iota$ satisfies
$\mathrm{Adv}(p, \kappa, \hat{g}) \le \mathrm{genFanoAdvantageBound}(\alpha, p, \epsilon)$. -/
theorem attackAdvantage_le_genFanoAdvantageBound_of_sibson
    [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] [MeasurableSpace Y]
    (hcard : 2 ≤ Fintype.card ι) {α ε : ℝ} (hα : 1 ≤ α) (hε : 0 ≤ ε)
    {p : PMF ι} (hp : baselineSuccessProb p < 1)
    (κ : Kernel ι Y) [IsMarkovKernel κ]
    (hMI : InformationTheory.sibsonMutualInfo (ENNReal.ofReal α)
      (escortPMF α (zero_lt_one.trans_le hα) p).toMeasure κ ≤ ENNReal.ofReal ε)
    {gHat : Y → ι} (hg : Measurable gHat) :
    attackAdvantage p κ gHat ≤ genFanoAdvantageBound α p ε := by
  rw [genFanoAdvantageBound_def]
  split_ifs with hle
  · exact attackAdvantage_le_one κ gHat hp
  · rw [attackAdvantage_eq_advantageFromError p κ hg]
    have hbound : renyiEntropyReal α p - ε ≤ Real.log (Fintype.card ι) := by
      linarith [renyiEntropyReal_le_log_card (zero_lt_one.trans_le hα) p]
    exact advantageFromError_anti hp (genFanoMinError_le_of_genFanoEpsFunc_nonpos hα hcard hbound
      ⟨attackErrorProb_nonneg p κ gHat, attackErrorProb_le_one p κ gHat⟩
      (genFanoEpsFunc_attackErrorProb_nonpos_of_sibson hcard hα hε p κ hMI hg))

/-- **Generalized Fano Reconstruction Advantage Upper Bound for randomized adversaries on
arbitrary measurable output spaces (Algorithm 2)**: for any measurable space $Y$, $|\iota| \ge 2$,
$\alpha \ge 1$, $\epsilon \ge 0$, $p^* < 1$, and $I_\alpha(X_\alpha, \kappa) \le \epsilon$, every
Markov decision kernel $\mathrm{adv} : Y \leadsto \iota$ satisfies
$\mathrm{Adv}(p, \kappa, \mathrm{adv}) \le \mathrm{genFanoAdvantageBound}(\alpha, p, \epsilon)$.
-/
theorem randAttackAdvantage_le_genFanoAdvantageBound_of_sibson
    [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] [MeasurableSpace Y]
    (hcard : 2 ≤ Fintype.card ι) {α ε : ℝ} (hα : 1 ≤ α) (hε : 0 ≤ ε)
    {p : PMF ι} (hp : baselineSuccessProb p < 1)
    (κ : Kernel ι Y) [IsMarkovKernel κ]
    (hMI : InformationTheory.sibsonMutualInfo (ENNReal.ofReal α)
      (escortPMF α (zero_lt_one.trans_le hα) p).toMeasure κ ≤ ENNReal.ofReal ε)
    (adv : Kernel Y ι) [IsMarkovKernel adv] :
    randAttackAdvantage p κ adv ≤ genFanoAdvantageBound α p ε := by
  rw [randAttackAdvantage_eq_attackAdvantage_id]
  exact attackAdvantage_le_genFanoAdvantageBound_of_sibson hcard hα hε hp (adv ∘ₖ κ)
    ((sibsonMutualInfo_escort_comp_le (zero_lt_one.trans_le hα) p κ adv).trans hMI)
    measurable_id

end Algorithm2

end Papers.arxiv_2210_13662

end
