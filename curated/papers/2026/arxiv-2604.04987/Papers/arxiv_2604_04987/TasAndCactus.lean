module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongchang Hao, Lili Mou, "Cactus:
   Accelerating Auto-Regressive Decoding with Constrained Acceptance Speculative Sampling",
   arXiv:2604.04987 (v1), https://arxiv.org/abs/2604.04987. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.FDivergence.Finite
public import PaperLib.InformationTheory.Entropy.Shannon
public import Papers.arxiv_2604_04987.SpeculativeSampling
public import Papers.arxiv_2604_04987.ConstrainedOptimization

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Typical Acceptance Sampling, Cactus Closed-Form Solution, and Conservativeness

Formalization of Proposition 4, Lemma 2, the
cross-entropy decomposition, Corollary 5, Corollary 6, and a concrete `Fin 3` joint
intended-domain witness of Yongchang Hao
and Lili Mou, *Cactus: Accelerating Auto-Regressive Decoding with Constrained Acceptance Speculative
Sampling* (`arXiv:2604.04987v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2604_04987.tas_crossEntropy_decomp`,
  `Papers.arxiv_2604_04987.tas_crossEntropy_decomp_real`: cross-entropy decomposition into
  Shannon entropy plus KL divergence.
* `Papers.arxiv_2604_04987.tasTwoPointWeights`, `Papers.arxiv_2604_04987.tasTwoPointDist`,
  `Papers.arxiv_2604_04987.tas_two_point_sum_le`,
  `Papers.arxiv_2604_04987.tas_two_point_excess_sum_le`,
  `Papers.arxiv_2604_04987.pmfCrossEntropy_tasTwoPointDist_le`,
  `Papers.arxiv_2604_04987.tas_two_point_opt`: two-point distribution family and cross-entropy
  minimization for fixed probability at the drafted token.
* `Papers.arxiv_2604_04987.IsFeasibleCrossEntropy`, `Papers.arxiv_2604_04987.tasOptGamma`,
  `Papers.arxiv_2604_04987.tas_feasible_isOptimal_of_argmax`,
  `Papers.arxiv_2604_04987.tas_feasible_isOptimal`,
  `Papers.arxiv_2604_04987.tas_one_feasible_iff`,
  `Papers.arxiv_2604_04987.tasOptGamma_eq_one_iff`,
  `Papers.arxiv_2604_04987.tasOptGamma_eq_min_ratio`: constrained cross-entropy optimality,
  exact unit-threshold equivalence, and closed-form ratio threshold.
* `Papers.arxiv_2604_04987.bernoulliKL`, `Papers.arxiv_2604_04987.bernoulliKLTaylor2`,
  `Papers.arxiv_2604_04987.cactusGammaRaw`, `Papers.arxiv_2604_04987.cactusGamma`,
  `Papers.arxiv_2604_04987.cactusDist`, `Papers.arxiv_2604_04987.hasDerivAt_bernoulliKL`,
  `Papers.arxiv_2604_04987.hasDerivAt_bernoulliKL_deriv`,
  `Papers.arxiv_2604_04987.hasDerivAt_bernoulliKL_deriv2`,
  `Papers.arxiv_2604_04987.bernoulliKL_taylor2_eq`,
  `Papers.arxiv_2604_04987.bernoulliKLTaylor2_eq_iff`: Bernoulli KL derivatives, quadratic
  Taylor approximation, and Cactus solution.
* `Papers.arxiv_2604_04987.bernoulliKL_lt_taylor2`,
  `Papers.arxiv_2604_04987.bernoulliKL_le_taylor2`,
  `Papers.arxiv_2604_04987.cactusGammaRaw_le_half_iff`,
  `Papers.arxiv_2604_04987.cactus_conservative_of_approx_le_half`,
  `Papers.arxiv_2604_04987.cactus_conservative`: conservativeness of the Cactus approximation
  in the low-probability regime `≤ 1 / 2`.
* `Papers.arxiv_2604_04987.tas_and_cactus_fin_three_witness`,
  `Papers.arxiv_2604_04987.tas_ratio_mode_counterexample`,
  `Papers.arxiv_2604_04987.tas_two_point_min_counterexample`: concrete `Fin 3` joint witness and
  errata counterexamples.

## Source correspondence

Corresponds to `content.tex` (`arXiv:2604.04987v1`):
* Cross-entropy decomposition: `tas_crossEntropy_decomp`.
* Lemma 2: `tasTwoPointWeights`,
  `tasTwoPointDist`, `tas_two_point_sum_le`, `tas_two_point_excess_sum_le`,
  `pmfCrossEntropy_tasTwoPointDist_le`, `tas_two_point_opt`.
* Proposition 4: `IsFeasibleCrossEntropy`,
  `tasOptGamma`, `tas_feasible_isOptimal_of_argmax`, `tas_feasible_isOptimal`,
  `tas_one_feasible_iff`, `tasOptGamma_eq_one_iff`, `tasOptGamma_eq_min_ratio`.
* Corollary 5: `bernoulliKL`,
  `bernoulliKLTaylor2`, `cactusGammaRaw`, `cactusGamma`, `cactusDist`,
  `hasDerivAt_bernoulliKL`, `hasDerivAt_bernoulliKL_deriv`, `bernoulliKL_taylor2_eq`,
  `bernoulliKLTaylor2_eq_iff`, `cactusDist_toReal_self`, `cactusDist_toReal_ne`.
* Corollary 6:
  `hasDerivAt_bernoulliKL_deriv2`, `bernoulliKL_lt_taylor2`, `bernoulliKL_le_taylor2`,
  `cactusGammaRaw_le_half_iff`, `cactus_conservative_of_approx_le_half`, `cactus_conservative`.

## Formalization Notes

In `arXiv:2604.04987v1` (Appendix `\label{apx:prf:tas}`):
1. Lemma 2 states that the two-point allocation achieves the *minimal*
   value of $\sum_{i \ne n} (q(i) - h(i)) \log(1 / q(i))$, and the preceding display writes that
   one must minimize this sum to satisfy $\sum_i (q(i) - h(i)) \log(1 / q(i)) \ge -\delta$.
   Because of the minus sign on $h(i)$ and the $\ge -\delta$ constraint direction, the two-point
   allocation actually achieves the *maximal* value of $\sum_{i \ne n} (q(i) - h(i)) \log(1/q(i))$
   (equivalently minimizing $\sum_{i \ne n} (h(i) - q(i)) \log(1 / q(i))$ and the cross-entropy
   $H_\times(h, q)$). For $q = (1/4, 1/4, 1/2)$, $n = 0$, $m = 2 = \mathrm{argmax}_i q(i)$,
   $\gamma = 0$, and $h = \delta_1$, the sum evaluates to $-\log 2 < 0$, strictly below the
   two-point value $0$ (`tas_two_point_min_counterexample`).
2. Lemma 2 and the proof of Proposition 4 select $m = \mathrm{argmax}_i q(i)$ globally
   and divide by $\log(q(m)/q(n))$ without restricting to $i \ne n$ or $q(n) < q(m)$. When $n$ is
   a mode of $q$ (for instance $q = (3/4, 1/4)$, $n = 0$, $\delta = 0$), choosing $m = n$ makes the
   two-point ansatz degenerate and $\log(q(m)/q(n)) = 0$, while choosing $m = 1$ gives
   $\log(q(1)/q(0)) < 0$ so the unflipped ratio formula evaluates to $3/4$ whereas
   `tasOptGamma q 0 0 = 1` (`tas_ratio_mode_counterexample`). Restricting $m$ to maximize $q$ over
   $i \ne n$ repairs Lemma 2 and `tas_feasible_isOptimal_of_argmax`, `tasOptGamma_eq_min_ratio`
   holds for $0 < q(n) < q(m)$, and `tasOptGamma_eq_one_iff` holds unconditionally.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2604_04987

/-! ### Cross-entropy decomposition -/

section CrossEntropyDecomp

/-- **Cross-entropy decomposition**: for any distributions `h` and `q` on `V`,
$H_\times(h, q) = H_1(h) + D_{\mathrm{KL}}(h \Vert q)$ in $\mathbb{R}_{\ge 0}^\infty$. -/
theorem tas_crossEntropy_decomp {V : Type*} (h q : PMF V) :
    InformationTheory.pmfCrossEntropy h q =
      InformationTheory.pmfShannonEntropy h +
        InformationTheory.pmfFDiv (fun t ↦ t * Real.log t) h q := by
  rw [InformationTheory.pmfCrossEntropy_eq_pmfShannonEntropy_add_klDiv_top,
    InformationTheory.pmfFDiv_mul_log_eq_klDiv]

/-- Real-valued cross-entropy decomposition on a finite vocabulary when `h.support ⊆ q.support`. -/
theorem tas_crossEntropy_decomp_real {V : Type*} [Fintype V] {h q : PMF V}
    (hsub : h.support ⊆ q.support) :
    (InformationTheory.pmfCrossEntropy h q).toReal =
      InformationTheory.pmfShannonEntropyReal h +
        (InformationTheory.pmfFDiv (fun t ↦ t * Real.log t) h q).toReal := by
  have hce_fin : InformationTheory.pmfCrossEntropy h q ≠ ⊤ := by
    rw [InformationTheory.pmfCrossEntropy_fintype hsub]; exact ENNReal.ofReal_ne_top
  have hsh_fin : InformationTheory.pmfShannonEntropy h ≠ ⊤ := by
    rw [InformationTheory.pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal]
    exact ENNReal.ofReal_ne_top
  have hkl_fin : InformationTheory.pmfFDiv (fun t ↦ t * Real.log t) h q ≠ ⊤ := by
    intro htop
    rw [tas_crossEntropy_decomp, htop, add_top] at hce_fin
    exact hce_fin rfl
  rw [tas_crossEntropy_decomp, ENNReal.toReal_add hsh_fin hkl_fin,
    InformationTheory.toReal_pmfShannonEntropy]

end CrossEntropyDecomp

/-! ### Two-point allocation and cross-entropy minimization -/

section TwoPointLemma

/-- Real weight vector assigning mass `γ` to `n`, mass `1 - γ` to `m`, and `0` elsewhere. -/
noncomputable def tasTwoPointWeights {V : Type*} [DecidableEq V]
    (n m : V) (γ : ℝ) (i : V) : ℝ :=
  if i = n then γ else if i = m then 1 - γ else 0

/-- Definitional unfolding of `tasTwoPointWeights`. -/
theorem tasTwoPointWeights_def {V : Type*} [DecidableEq V] (n m : V) (γ : ℝ) (i : V) :
    tasTwoPointWeights n m γ i = if i = n then γ else if i = m then 1 - γ else 0 := rfl

/-- Evaluation of `tasTwoPointWeights` at `n`. -/
@[simp, grind =]
theorem tasTwoPointWeights_self {V : Type*} [DecidableEq V] (n m : V) (γ : ℝ) :
    tasTwoPointWeights n m γ n = γ := by simp [tasTwoPointWeights_def]

/-- Evaluation of `tasTwoPointWeights` at `m ≠ n`. -/
@[simp, grind =]
theorem tasTwoPointWeights_right {V : Type*} [DecidableEq V] {n m : V} (hnm : n ≠ m) (γ : ℝ) :
    tasTwoPointWeights n m γ m = 1 - γ := by
  rw [tasTwoPointWeights_def, ite_eq_right hnm.symm, ite_eq_left rfl]

/-- Evaluation of `tasTwoPointWeights` away from `{n, m}`. -/
@[simp, grind =]
theorem tasTwoPointWeights_of_ne {V : Type*} [DecidableEq V] {n m i : V} (γ : ℝ)
    (hin : i ≠ n) (him : i ≠ m) : tasTwoPointWeights n m γ i = 0 := by
  rw [tasTwoPointWeights_def, ite_eq_right hin, ite_eq_right him]

/-- When `n ≠ m` and `0 ≤ γ ≤ 1`, `tasTwoPointWeights n m γ` is a finite probability
distribution. -/
theorem isProbDist_tasTwoPointWeights {V : Type*} [Fintype V] [DecidableEq V]
    {n m : V} (hnm : n ≠ m) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    ProbabilityTheory.IsProbDist (tasTwoPointWeights n m γ) := by
  refine ProbabilityTheory.isProbDist_iff.mpr ⟨fun i ↦ ?_, ?_⟩
  · by_cases hin : i = n
    · subst hin; simpa using hγ0
    · by_cases him : i = m
      · subst him; rw [tasTwoPointWeights_right hnm]; exact sub_nonneg.mpr hγ1
      · rw [tasTwoPointWeights_of_ne γ hin him]
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ n), tasTwoPointWeights_self,
      ← Finset.add_sum_erase (Finset.univ.erase n) _
        (Finset.mem_erase.mpr ⟨hnm.symm, Finset.mem_univ m⟩), tasTwoPointWeights_right hnm,
      Finset.sum_eq_zero fun i hi ↦ by
        have hi' := Finset.mem_erase.mp hi
        exact tasTwoPointWeights_of_ne γ (Finset.mem_erase.mp hi'.2).1 hi'.1]
    ring

/-- Two-point probability mass function concentrating mass `γ` on `n` and `1 - γ` on `m`. -/
noncomputable def tasTwoPointDist {V : Type*} [Fintype V] [DecidableEq V]
    (n m : V) (hnm : n ≠ m) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) : PMF V :=
  (isProbDist_tasTwoPointWeights hnm hγ0 hγ1).toPMF

/-- Definitional unfolding of `tasTwoPointDist`. -/
theorem tasTwoPointDist_def {V : Type*} [Fintype V] [DecidableEq V]
    (n m : V) (hnm : n ≠ m) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    tasTwoPointDist n m hnm γ hγ0 hγ1 = (isProbDist_tasTwoPointWeights hnm hγ0 hγ1).toPMF := rfl

/-- Evaluation of `tasTwoPointDist` at `n`. -/
@[grind =] theorem tasTwoPointDist_apply_self {V : Type*} [Fintype V] [DecidableEq V]
    (n m : V) (hnm : n ≠ m) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    tasTwoPointDist n m hnm γ hγ0 hγ1 n = ENNReal.ofReal γ := by
  rw [tasTwoPointDist_def, ProbabilityTheory.IsProbDist.toPMF_apply, tasTwoPointWeights_self]

/-- Evaluation of `tasTwoPointDist` at `m`. -/
@[grind =] theorem tasTwoPointDist_apply_right {V : Type*} [Fintype V] [DecidableEq V]
    (n m : V) (hnm : n ≠ m) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    tasTwoPointDist n m hnm γ hγ0 hγ1 m = ENNReal.ofReal (1 - γ) := by
  rw [tasTwoPointDist_def, ProbabilityTheory.IsProbDist.toPMF_apply, tasTwoPointWeights_right hnm]

/-- Evaluation of `tasTwoPointDist` away from `{n, m}`. -/
@[grind =] theorem tasTwoPointDist_apply_of_ne {V : Type*} [Fintype V] [DecidableEq V]
    (n m : V) (hnm : n ≠ m) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {i : V} (hin : i ≠ n) (him : i ≠ m) : tasTwoPointDist n m hnm γ hγ0 hγ1 i = 0 := by
  rw [tasTwoPointDist_def, ProbabilityTheory.IsProbDist.toPMF_apply,
    tasTwoPointWeights_of_ne γ hin him, ENNReal.ofReal_zero]

/-- Real mass of `tasTwoPointDist` at `n`. -/
theorem tasTwoPointDist_toReal_self {V : Type*} [Fintype V] [DecidableEq V]
    (n m : V) (hnm : n ≠ m) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    (tasTwoPointDist n m hnm γ hγ0 hγ1 n).toReal = γ := by
  rw [tasTwoPointDist_apply_self, ENNReal.toReal_ofReal hγ0]

/-- Real mass of `tasTwoPointDist` at `m`. -/
theorem tasTwoPointDist_toReal_right {V : Type*} [Fintype V] [DecidableEq V]
    (n m : V) (hnm : n ≠ m) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    (tasTwoPointDist n m hnm γ hγ0 hγ1 m).toReal = 1 - γ := by
  rw [tasTwoPointDist_apply_right, ENNReal.toReal_ofReal (sub_nonneg.mpr hγ1)]

/-- Real mass of `tasTwoPointDist` away from `{n, m}`. -/
theorem tasTwoPointDist_toReal_of_ne {V : Type*} [Fintype V] [DecidableEq V]
    (n m : V) (hnm : n ≠ m) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {i : V} (hin : i ≠ n) (him : i ≠ m) : (tasTwoPointDist n m hnm γ hγ0 hγ1 i).toReal = 0 := by
  rw [tasTwoPointDist_apply_of_ne n m hnm γ hγ0 hγ1 hin him, ENNReal.toReal_zero]

/-- At `γ = 1`, `tasTwoPointDist` reduces to `PMF.pure n`. -/
@[simp, grind =] theorem tasTwoPointDist_one {V : Type*} [Fintype V] [DecidableEq V]
    (n m : V) (hnm : n ≠ m) (hγ0 : 0 ≤ (1 : ℝ)) (hγ1 : (1 : ℝ) ≤ 1) :
    tasTwoPointDist n m hnm 1 hγ0 hγ1 = PMF.pure n := by
  ext i; by_cases hin : i = n
  · subst hin; simp [tasTwoPointDist_apply_self]
  · by_cases him : i = m
    · subst him; simp [tasTwoPointDist_apply_right, hnm.symm]
    · simp [tasTwoPointDist_apply_of_ne, hin, him]

/-- At `γ = 0`, `tasTwoPointDist` reduces to `PMF.pure m`. -/
@[simp, grind =]
theorem tasTwoPointDist_zero {V : Type*} [Fintype V] [DecidableEq V]
    (n m : V) (hnm : n ≠ m) (hγ0 : 0 ≤ (0 : ℝ)) (hγ1 : (0 : ℝ) ≤ 1) :
    tasTwoPointDist n m hnm 0 hγ0 hγ1 = PMF.pure m := by
  ext i; by_cases hin : i = n
  · subst hin; simp [tasTwoPointDist_apply_self, hnm]
  · by_cases him : i = m
    · subst him; simp [tasTwoPointDist_apply_right]
    · simp [tasTwoPointDist_apply_of_ne, hin, him]

private lemma sum_erase_toReal_sub {V : Type*} [Fintype V] [DecidableEq V]
    (h : PMF V) (n : V) :
    ∑ i ∈ Finset.univ.erase n, (h i).toReal = 1 - (h n).toReal := by
  have htot := h.sum_toReal_eq_one
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ n)] at htot; linarith

private lemma tasTwoPointDist_support_subset {V : Type*} [Fintype V] [DecidableEq V]
    {q : PMF V} {n m : V} (hnm : n ≠ m) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hqn : q n ≠ 0 ∨ γ = 0) (hqm : q m ≠ 0) :
    (tasTwoPointDist n m hnm γ hγ0 hγ1).support ⊆ q.support := by
  intro i hi; rw [PMF.mem_support_iff] at hi ⊢
  by_cases hin : i = n
  · subst hin; rcases hqn with h | rfl
    · exact h
    · rw [tasTwoPointDist_apply_self, ENNReal.ofReal_zero] at hi; exact absurd rfl hi
  · by_cases him : i = m
    · subst him; exact hqm
    · exfalso; exact hi (tasTwoPointDist_apply_of_ne n m hnm γ hγ0 hγ1 hin him)

private lemma pmfCrossEntropy_tasTwoPointDist {V : Type*} [Fintype V] [DecidableEq V]
    {q : PMF V} {n m : V} (hnm : n ≠ m) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hqn : q n ≠ 0 ∨ γ = 0) (hqm : q m ≠ 0) :
    InformationTheory.pmfCrossEntropy (tasTwoPointDist n m hnm γ hγ0 hγ1) q =
      ENNReal.ofReal (γ * (-Real.log (q n).toReal) + (1 - γ) * (-Real.log (q m).toReal)) := by
  rw [InformationTheory.pmfCrossEntropy_fintype
    (tasTwoPointDist_support_subset hnm hγ0 hγ1 hqn hqm)]
  congr 1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ n),
    ← Finset.add_sum_erase (Finset.univ.erase n) _
      (Finset.mem_erase.mpr ⟨hnm.symm, Finset.mem_univ m⟩),
    tasTwoPointDist_toReal_self, tasTwoPointDist_toReal_right]
  have hrest : ∑ i ∈ (Finset.univ.erase n).erase m,
      -(tasTwoPointDist n m hnm γ hγ0 hγ1 i).toReal * Real.log (q i).toReal = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      have hi' := Finset.mem_erase.mp hi
      have hin := (Finset.mem_erase.mp hi'.2).1
      rw [tasTwoPointDist_toReal_of_ne n m hnm γ hγ0 hγ1 hin hi'.1]; ring
  rw [hrest]; ring

/-- **Two-point off-token sum inequality**: for any `q`, `m ≠ n` maximizing `q` on `i ≠ n`,
`γ ∈ [0, 1]`, and any `h` with `(h n).toReal = γ` and `h.support ⊆ q.support`, the two-point
distribution maximizes $\sum_{i \ne n} (q(i) - h(i))(-\log q(i))$. -/
theorem tas_two_point_sum_le {V : Type*} [Fintype V] [DecidableEq V]
    {q : PMF V} {n m : V} (hnm : n ≠ m) (hm_max : ∀ i ≠ n, (q i).toReal ≤ (q m).toReal)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) {h : PMF V} (hhn : (h n).toReal = γ)
    (hsub : h.support ⊆ q.support) :
    ∑ i ∈ Finset.univ.erase n, ((q i).toReal - (h i).toReal) * (-Real.log (q i).toReal) ≤
      ∑ i ∈ Finset.univ.erase n,
        ((q i).toReal - (tasTwoPointDist n m hnm γ hγ0 hγ1 i).toReal) *
          (-Real.log (q i).toReal) := by
  have hle_sum :
      ∑ i ∈ Finset.univ.erase n, (h i).toReal * (-Real.log (q m).toReal) ≤
        ∑ i ∈ Finset.univ.erase n, (h i).toReal * (-Real.log (q i).toReal) := by
    refine Finset.sum_le_sum fun i hi ↦ ?_
    by_cases hhi : h i = 0
    · simp [hhi]
    · have hqi_pos : 0 < (q i).toReal :=
        ENNReal.toReal_pos (hsub ((h.mem_support_iff i).2 hhi)) (q.apply_ne_top i)
      exact mul_le_mul_of_nonneg_left
        (neg_le_neg (Real.log_le_log hqi_pos (hm_max i (Finset.ne_of_mem_erase hi))))
        ENNReal.toReal_nonneg
  have htwo :
      ∑ i ∈ Finset.univ.erase n,
          (tasTwoPointDist n m hnm γ hγ0 hγ1 i).toReal * (-Real.log (q i).toReal) =
        (1 - γ) * (-Real.log (q m).toReal) := by
    rw [← Finset.add_sum_erase (Finset.univ.erase n) _
        (Finset.mem_erase.mpr ⟨hnm.symm, Finset.mem_univ m⟩), tasTwoPointDist_toReal_right]
    have hrest : ∑ i ∈ (Finset.univ.erase n).erase m,
        (tasTwoPointDist n m hnm γ hγ0 hγ1 i).toReal * (-Real.log (q i).toReal) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        have hi' := Finset.mem_erase.mp hi
        rw [tasTwoPointDist_toReal_of_ne n m hnm γ hγ0 hγ1 (Finset.mem_erase.mp hi'.2).1 hi'.1,
          zero_mul]
    rw [hrest, add_zero]
  have hh_mass : ∑ i ∈ Finset.univ.erase n, (h i).toReal = 1 - γ := by
    rw [sum_erase_toReal_sub h n, hhn]
  rw [← Finset.sum_mul, hh_mass, ← htwo] at hle_sum
  have hsub1 : ∀ r : PMF V,
      ∑ i ∈ Finset.univ.erase n, ((q i).toReal - (r i).toReal) * (-Real.log (q i).toReal) =
        ∑ i ∈ Finset.univ.erase n, (q i).toReal * (-Real.log (q i).toReal) -
          ∑ i ∈ Finset.univ.erase n, (r i).toReal * (-Real.log (q i).toReal) :=
    fun r ↦ by simp_rw [sub_mul, Finset.sum_sub_distrib]
  rw [hsub1 h, hsub1 (tasTwoPointDist n m hnm γ hγ0 hγ1)]; exact sub_le_sub_left hle_sum _

/-- **Two-point off-token excess-mass minimization**: the two-point distribution minimizes
$\sum_{i \ne n} (h(i) - q(i))(-\log q(i))$ over all `h` with `(h n).toReal = γ` and
`h.support ⊆ q.support`. -/
theorem tas_two_point_excess_sum_le {V : Type*} [Fintype V] [DecidableEq V]
    {q : PMF V} {n m : V} (hnm : n ≠ m) (hm_max : ∀ i ≠ n, (q i).toReal ≤ (q m).toReal)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) {h : PMF V} (hhn : (h n).toReal = γ)
    (hsub : h.support ⊆ q.support) :
    ∑ i ∈ Finset.univ.erase n,
        ((tasTwoPointDist n m hnm γ hγ0 hγ1 i).toReal - (q i).toReal) * (-Real.log (q i).toReal) ≤
      ∑ i ∈ Finset.univ.erase n, ((h i).toReal - (q i).toReal) * (-Real.log (q i).toReal) := by
  have hle := neg_le_neg (tas_two_point_sum_le hnm hm_max hγ0 hγ1 hhn hsub)
  simpa only [← Finset.sum_neg_distrib, ← neg_mul, neg_sub] using hle

/-- **Unconditional cross-entropy optimality of the two-point allocation**: for any `q`, any
`m ≠ n` maximizing `q` on `i ≠ n`, any `γ ∈ [0, 1]`, and any `h : PMF V` with `(h n).toReal = γ`,
`pmfCrossEntropy (tasTwoPointDist n m hnm γ hγ0 hγ1) q ≤ pmfCrossEntropy h q`. -/
theorem pmfCrossEntropy_tasTwoPointDist_le {V : Type*} [Fintype V] [DecidableEq V]
    {q : PMF V} {n m : V} (hnm : n ≠ m) (hm_max : ∀ i ≠ n, (q i).toReal ≤ (q m).toReal)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) {h : PMF V} (hhn : (h n).toReal = γ) :
    InformationTheory.pmfCrossEntropy (tasTwoPointDist n m hnm γ hγ0 hγ1) q ≤
      InformationTheory.pmfCrossEntropy h q := by
  by_cases hsub : h.support ⊆ q.support; swap
  · rw [tas_crossEntropy_decomp h q, InformationTheory.pmfFDiv_of_not_support_subset _ hsub,
      add_top]
    exact le_top
  by_cases hqm : q m = 0
  · have hq_zero : ∀ i ≠ n, q i = 0 := fun i hi ↦ by
      have hle := hm_max i hi; rw [hqm, ENNReal.toReal_zero] at hle
      exact ((ENNReal.toReal_eq_zero_iff _).1
        (le_antisymm hle ENNReal.toReal_nonneg)).resolve_right (q.apply_ne_top i)
    have hh_zero : ∀ i ∈ Finset.univ.erase n, (h i).toReal = 0 := fun i hi ↦ by
      by_cases hhi : h i = 0
      · simp [hhi]
      · exfalso; exact hsub ((h.mem_support_iff i).2 hhi) (hq_zero i (Finset.ne_of_mem_erase hi))
    have hγ_one : γ = 1 := by
      have hsum : ∑ i ∈ Finset.univ.erase n, (h i).toReal = 0 := Finset.sum_eq_zero hh_zero
      rw [sum_erase_toReal_sub h n, hhn] at hsum; linarith
    have hqn_one : q n = 1 := by
      have hsum := sum_erase_toReal_sub q n
      have hz : ∑ i ∈ Finset.univ.erase n, (q i).toReal = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by simp [hq_zero i (Finset.ne_of_mem_erase hi)]
      rw [hz] at hsum
      have hq1 : (q n).toReal = 1 := by linarith
      rw [← ENNReal.ofReal_toReal (q.apply_ne_top n), hq1, ENNReal.ofReal_one]
    subst hγ_one
    rw [tasTwoPointDist_one, InformationTheory.pmfCrossEntropy_pure_left, hqn_one,
      ENNReal.log_one, neg_zero, EReal.toENNReal_zero]
    exact bot_le
  · have hqn : q n ≠ 0 ∨ γ = 0 := by
      rcases hγ0.eq_or_lt with rfl | hγ_pos
      · exact Or.inr rfl
      · left; exact hsub ((h.mem_support_iff n).2 fun hn0 ↦ by
          rw [hn0, ENNReal.toReal_zero] at hhn; linarith)
    have htwo_sub := tasTwoPointDist_support_subset hnm hγ0 hγ1 hqn hqm
    have hsum_le := tas_two_point_sum_le hnm hm_max hγ0 hγ1 hhn hsub
    have hce_two :
        ∑ i : V, -(tasTwoPointDist n m hnm γ hγ0 hγ1 i).toReal * Real.log (q i).toReal ≤
          ∑ i : V, -(h i).toReal * Real.log (q i).toReal := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ n),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ n),
        tasTwoPointDist_toReal_self, hhn]
      simp_rw [neg_mul]
      refine add_le_add le_rfl ?_
      have hrew : ∀ (r : PMF V),
          ∑ i ∈ Finset.univ.erase n, -((r i).toReal * Real.log (q i).toReal) =
            ∑ i ∈ Finset.univ.erase n, (q i).toReal * (-Real.log (q i).toReal) -
              ∑ i ∈ Finset.univ.erase n, ((q i).toReal - (r i).toReal) * (-Real.log (q i).toReal) :=
        fun r ↦ by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hrew (tasTwoPointDist n m hnm γ hγ0 hγ1), hrew h]
      exact sub_le_sub_left hsum_le _
    rw [InformationTheory.pmfCrossEntropy_fintype htwo_sub,
      InformationTheory.pmfCrossEntropy_fintype hsub]
    exact ENNReal.ofReal_le_ofReal hce_two

/-- **Two-point off-token optimality**: for `m ≠ n` maximizing `q` on `i ≠ n`, `γ ∈ [0, 1]`,
and any `h` with `(h n).toReal = γ` and `h.support ⊆ q.support`, the two-point distribution
maximizes $\sum_{i \ne n} (q(i) - h(i))(-\log q(i))$ and minimizes `pmfCrossEntropy · q`. -/
theorem tas_two_point_opt {V : Type*} [Fintype V] [DecidableEq V]
    {q : PMF V} {n m : V} (hnm : n ≠ m) (hm_max : ∀ i ≠ n, (q i).toReal ≤ (q m).toReal)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) {h : PMF V} (hhn : (h n).toReal = γ)
    (hsub : h.support ⊆ q.support) :
    (∑ i ∈ Finset.univ.erase n, ((q i).toReal - (h i).toReal) * (-Real.log (q i).toReal) ≤
      ∑ i ∈ Finset.univ.erase n,
        ((q i).toReal - (tasTwoPointDist n m hnm γ hγ0 hγ1 i).toReal) * (-Real.log (q i).toReal)) ∧
      InformationTheory.pmfCrossEntropy (tasTwoPointDist n m hnm γ hγ0 hγ1) q ≤
        InformationTheory.pmfCrossEntropy h q :=
  ⟨tas_two_point_sum_le hnm hm_max hγ0 hγ1 hhn hsub,
   pmfCrossEntropy_tasTwoPointDist_le hnm hm_max hγ0 hγ1 hhn⟩

end TwoPointLemma

/-! ### Proposition 4: TAS as constrained cross-entropy optimization -/

section TasOptimization

/-- Cross-entropy feasibility predicate `pmfCrossEntropy h q ≤ pmfShannonEntropy q + ofReal δ`. -/
def IsFeasibleCrossEntropy {V : Type*} (q : PMF V) (δ : ℝ) (h : PMF V) : Prop :=
  InformationTheory.pmfCrossEntropy h q ≤
    InformationTheory.pmfShannonEntropy q + ENNReal.ofReal δ

/-- Definitional unfolding of `IsFeasibleCrossEntropy`. -/
theorem isFeasibleCrossEntropy_def {V : Type*} (q : PMF V) (δ : ℝ) (h : PMF V) :
    IsFeasibleCrossEntropy q δ h =
      (InformationTheory.pmfCrossEntropy h q ≤
        InformationTheory.pmfShannonEntropy q + ENNReal.ofReal δ) := rfl

/-- Characterization of `IsFeasibleCrossEntropy`. -/
@[simp, grind =]
theorem isFeasibleCrossEntropy_iff {V : Type*} (q : PMF V) (δ : ℝ) (h : PMF V) :
    IsFeasibleCrossEntropy q δ h ↔
      InformationTheory.pmfCrossEntropy h q ≤
        InformationTheory.pmfShannonEntropy q + ENNReal.ofReal δ := Iff.rfl

/-- The reference distribution `q` itself is always cross-entropy feasible. -/
theorem isFeasibleCrossEntropy_self {V : Type*} (q : PMF V) (δ : ℝ) :
    IsFeasibleCrossEntropy q δ q := by
  rw [isFeasibleCrossEntropy_iff, InformationTheory.pmfCrossEntropy_self]
  exact le_self_add

/-- Optimal mass `γ^* ∈ [0, 1]` at token `n` under the cross-entropy constraint
`H_×(h, q) ≤ H_1(q) + δ`. -/
noncomputable def tasOptGamma {V : Type*} (q : PMF V) (δ : ℝ) (n : V) : ℝ :=
  sSup {γ ∈ Set.Icc (0 : ℝ) 1 | ∃ h : PMF V, (h n).toReal = γ ∧ IsFeasibleCrossEntropy q δ h}

/-- Definitional unfolding of `tasOptGamma`. -/
theorem tasOptGamma_def {V : Type*} (q : PMF V) (δ : ℝ) (n : V) :
    tasOptGamma q δ n = sSup {γ ∈ Set.Icc (0 : ℝ) 1 |
      ∃ h : PMF V, (h n).toReal = γ ∧ IsFeasibleCrossEntropy q δ h} := rfl

private lemma tasOptGamma_set_nonempty {V : Type*} (q : PMF V) (δ : ℝ) (n : V) :
    {γ ∈ Set.Icc (0 : ℝ) 1 | ∃ h : PMF V, (h n).toReal = γ ∧
      IsFeasibleCrossEntropy q δ h}.Nonempty :=
  ⟨(q n).toReal, ⟨ENNReal.toReal_nonneg, ENNReal.toReal_mono ENNReal.one_ne_top (q.coe_le_one n)⟩,
    q, rfl, isFeasibleCrossEntropy_self q δ⟩

private lemma tasOptGamma_set_bddAbove {V : Type*} (q : PMF V) (δ : ℝ) (n : V) :
    BddAbove {γ ∈ Set.Icc (0 : ℝ) 1 |
      ∃ h : PMF V, (h n).toReal = γ ∧ IsFeasibleCrossEntropy q δ h} :=
  ⟨1, fun _ hγ ↦ hγ.1.2⟩

/-- Lower bound `(q n).toReal ≤ tasOptGamma q δ n`. -/
theorem self_le_tasOptGamma {V : Type*} (q : PMF V) (δ : ℝ) (n : V) :
    (q n).toReal ≤ tasOptGamma q δ n :=
  le_csSup (tasOptGamma_set_bddAbove q δ n)
    ⟨⟨ENNReal.toReal_nonneg, ENNReal.toReal_mono ENNReal.one_ne_top (q.coe_le_one n)⟩,
      q, rfl, isFeasibleCrossEntropy_self q δ⟩

/-- Bounds `tasOptGamma q δ n ∈ [0, 1]`. -/
theorem tasOptGamma_mem_Icc {V : Type*} (q : PMF V) (δ : ℝ) (n : V) :
    tasOptGamma q δ n ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨ENNReal.toReal_nonneg.trans (self_le_tasOptGamma q δ n),
    csSup_le (tasOptGamma_set_nonempty q δ n) fun _ hγ ↦ hγ.1.2⟩

private lemma pmf_eq_pure_of_apply_toReal_one {V : Type*} [Finite V]
    {q : PMF V} {n : V} (hqn : (q n).toReal = 1) : q = PMF.pure n := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hzero : ∀ i ∈ Finset.univ.erase n, (q i).toReal = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ ENNReal.toReal_nonneg).mp
      (by rw [sum_erase_toReal_sub q n, hqn, sub_self])
  ext i; by_cases hi : i = n
  · subst hi; rw [PMF.pure_apply, ite_eq_left rfl, ← ENNReal.ofReal_toReal (q.apply_ne_top i),
      hqn, ENNReal.ofReal_one]
  · rw [PMF.pure_apply, ite_eq_right hi, ← ENNReal.ofReal_toReal (q.apply_ne_top i),
      hzero i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩), ENNReal.ofReal_zero]

private lemma tasOptGamma_eq_zero_of_apply_zero {V : Type*} [Finite V]
    {q : PMF V} {δ : ℝ} {n : V} (hqn : q n = 0) : tasOptGamma q δ n = 0 := by
  let _ : Fintype V := Fintype.ofFinite V
  have hset : {γ ∈ Set.Icc (0 : ℝ) 1 |
      ∃ h : PMF V, (h n).toReal = γ ∧ IsFeasibleCrossEntropy q δ h} = {0} := by
    ext γ; simp only [mem_ofPred_eq, mem_Icc, mem_singleton_iff]
    refine ⟨fun ⟨_, h, hhn, hfeas⟩ ↦ ?_, fun h ↦ ?_⟩
    · have hsub : h.support ⊆ q.support := by
        by_contra hnsub
        rw [isFeasibleCrossEntropy_iff, tas_crossEntropy_decomp,
          InformationTheory.pmfFDiv_of_not_support_subset _ hnsub, add_top] at hfeas
        have hlt : InformationTheory.pmfShannonEntropy q + ENNReal.ofReal δ < ⊤ :=
          ENNReal.add_lt_top.mpr ⟨by
            rw [InformationTheory.pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal]
            exact ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩
        exact not_lt_of_ge hfeas hlt
      have hn0 : h n = 0 := by_contra fun hne ↦ (q.mem_support_iff n).1
        (hsub ((h.mem_support_iff n).2 hne)) hqn
      rw [← hhn, hn0, ENNReal.toReal_zero]
    · subst h; exact ⟨⟨le_rfl, zero_le_one⟩, q, by simp [hqn], isFeasibleCrossEntropy_self q δ⟩
  rw [tasOptGamma_def, hset, csSup_singleton]

private lemma shannon_add_ofReal_eq {V : Type*} [Fintype V] (q : PMF V) (δ : ℝ) :
    InformationTheory.pmfShannonEntropy q + ENNReal.ofReal δ =
      ENNReal.ofReal (InformationTheory.pmfShannonEntropyReal q + max δ 0) := by
  have hmax : ENNReal.ofReal δ = ENNReal.ofReal (max δ 0) := by
    by_cases hδ : 0 ≤ δ
    · rw [max_eq_left hδ]
    · rw [ENNReal.ofReal_of_nonpos (le_of_not_ge hδ), max_eq_right (le_of_not_ge hδ),
        ENNReal.ofReal_zero]
  rw [InformationTheory.pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal, hmax,
    ← ENNReal.ofReal_add (InformationTheory.pmfShannonEntropyReal_nonneg q) (le_max_right δ 0)]

private lemma tasOptGamma_set_eq_of_pos {V : Type*} [Fintype V]
    {q : PMF V} (δ : ℝ) {n m : V} (hnm : n ≠ m)
    (hm_max : ∀ i ≠ n, (q i).toReal ≤ (q m).toReal) (hqn : q n ≠ 0) (hqm : q m ≠ 0) :
    {γ ∈ Set.Icc (0 : ℝ) 1 | ∃ h : PMF V, (h n).toReal = γ ∧ IsFeasibleCrossEntropy q δ h} =
      Set.Icc (0 : ℝ) 1 ∩
        (fun γ ↦ γ * (-Real.log (q n).toReal) + (1 - γ) * (-Real.log (q m).toReal)) ⁻¹'
          Set.Iic (InformationTheory.pmfShannonEntropyReal q + max δ 0) := by
  classical
  ext γ; simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Iic]
  refine ⟨fun ⟨hγ, h, hhn, hfeas⟩ ↦ ⟨hγ, ?_⟩, fun ⟨hγ, hle⟩ ↦ ⟨hγ, ?_⟩⟩
  · rw [isFeasibleCrossEntropy_iff] at hfeas
    have htwo := (pmfCrossEntropy_tasTwoPointDist_le hnm hm_max hγ.1 hγ.2 hhn).trans hfeas
    rw [pmfCrossEntropy_tasTwoPointDist hnm hγ.1 hγ.2 (Or.inl hqn) hqm,
      shannon_add_ofReal_eq] at htwo
    exact (ENNReal.ofReal_le_ofReal_iff
      (add_nonneg (InformationTheory.pmfShannonEntropyReal_nonneg q) (le_max_right δ 0))).1 htwo
  · refine ⟨tasTwoPointDist n m hnm γ hγ.1 hγ.2, tasTwoPointDist_toReal_self n m hnm γ hγ.1 hγ.2,
      ?_⟩
    rw [isFeasibleCrossEntropy_iff, pmfCrossEntropy_tasTwoPointDist hnm hγ.1 hγ.2 (Or.inl hqn) hqm,
      shannon_add_ofReal_eq]
    exact ENNReal.ofReal_le_ofReal hle

private lemma tasTwoPointDist_eq_pure_of_one {V : Type*} [Fintype V] [DecidableEq V]
    {n m : V} (hnm : n ≠ m) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (h1 : γ = 1) :
    tasTwoPointDist n m hnm γ hγ0 hγ1 = PMF.pure n := by
  ext i; by_cases hin : i = n
  · subst hin; simp [h1]
  · by_cases him : i = m
    · subst him; simp [h1, hnm.symm]
    · simp [tasTwoPointDist_apply_of_ne, hin, him]

private lemma pmf_eq_pure_of_erase_empty {V : Type*} [Fintype V] [DecidableEq V]
    {n : V} (hne : Finset.univ.erase n = ∅) (r : PMF V) : r = PMF.pure n := by
  have huniq : ∀ x : V, x = n := fun x ↦ by_contra fun hxn ↦ by
    have : x ∈ Finset.univ.erase n := Finset.mem_erase.mpr ⟨hxn, Finset.mem_univ x⟩
    rw [hne] at this; exact Finset.notMem_empty x this
  ext x; rw [huniq x]
  have hr1 : (r n).toReal = 1 := by
    have hs := r.sum_toReal_eq_one
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ n), hne, Finset.sum_empty, add_zero] at hs
    exact hs
  rw [show r n = 1 from by rw [← ENNReal.ofReal_toReal (r.apply_ne_top n), hr1, ENNReal.ofReal_one]]
  simp

private lemma tasOptGamma_mem_set_of_argmax {V : Type*} [Fintype V] [DecidableEq V]
    (q : PMF V) (δ : ℝ) {n m : V} (hnm : n ≠ m)
    (hm_max : ∀ i ≠ n, (q i).toReal ≤ (q m).toReal) :
    IsFeasibleCrossEntropy q δ (tasTwoPointDist n m hnm (tasOptGamma q δ n)
      (tasOptGamma_mem_Icc q δ n).1 (tasOptGamma_mem_Icc q δ n).2) := by
  have hmem := tasOptGamma_mem_Icc q δ n
  by_cases hqn : q n = 0
  · have hopt0 : tasOptGamma q δ n = 0 := tasOptGamma_eq_zero_of_apply_zero hqn
    exact (pmfCrossEntropy_tasTwoPointDist_le hnm hm_max hmem.1 hmem.2
      (h := q) (by rw [hqn, ENNReal.toReal_zero, hopt0])).trans (isFeasibleCrossEntropy_self q δ)
  · by_cases hqm : q m = 0
    · have hq_zero : ∀ i ≠ n, q i = 0 := fun i hi ↦ by
        have hle := hm_max i hi; rw [hqm, ENNReal.toReal_zero] at hle
        exact ((ENNReal.toReal_eq_zero_iff _).1
          (le_antisymm hle ENNReal.toReal_nonneg)).resolve_right (q.apply_ne_top i)
      have hq1 : (q n).toReal = 1 := by
        have hsum := sum_erase_toReal_sub q n
        have hz : ∑ i ∈ Finset.univ.erase n, (q i).toReal = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by simp [hq_zero i (Finset.ne_of_mem_erase hi)]
        linarith
      have hopt1 : tasOptGamma q δ n = 1 := le_antisymm hmem.2 (hq1 ▸ self_le_tasOptGamma q δ n)
      rw [tasTwoPointDist_eq_pure_of_one hnm hmem.1 hmem.2 hopt1,
        ← pmf_eq_pure_of_apply_toReal_one hq1]
      exact isFeasibleCrossEntropy_self q δ
    · let φ : ℝ → ℝ := fun γ ↦ γ * (-Real.log (q n).toReal) + (1 - γ) * (-Real.log (q m).toReal)
      let B : ℝ := InformationTheory.pmfShannonEntropyReal q + max δ 0
      have hclosed : IsClosed (Set.Icc (0 : ℝ) 1 ∩ φ ⁻¹' Set.Iic B) :=
        isClosed_Icc.inter (isClosed_Iic.preimage (by fun_prop))
      have hset_eq :
          {γ ∈ Set.Icc (0 : ℝ) 1 | ∃ h : PMF V, (h n).toReal = γ ∧ IsFeasibleCrossEntropy q δ h} =
            Set.Icc (0 : ℝ) 1 ∩ φ ⁻¹' Set.Iic B :=
        tasOptGamma_set_eq_of_pos δ hnm hm_max hqn hqm
      have hsup_mem := hclosed.csSup_mem
        (hset_eq ▸ tasOptGamma_set_nonempty q δ n) (hset_eq ▸ tasOptGamma_set_bddAbove q δ n)
      have hsup_eq : sSup (Set.Icc (0 : ℝ) 1 ∩ φ ⁻¹' Set.Iic B) = tasOptGamma q δ n := by
        rw [← hset_eq, tasOptGamma_def]
      rw [hsup_eq] at hsup_mem
      rw [isFeasibleCrossEntropy_iff,
        pmfCrossEntropy_tasTwoPointDist hnm hmem.1 hmem.2 (Or.inl hqn) hqm,
        shannon_add_ofReal_eq]
      exact ENNReal.ofReal_le_ofReal hsup_mem.2

/-- **Two-point TAS optimality**: given `m ≠ n` maximizing `q` on `i ≠ n`, the two-point
distribution `tasTwoPointDist n m hnm (tasOptGamma q δ n) ...` is cross-entropy feasible and
maximizes `acceptObjective p · n` over all cross-entropy feasible distributions `h`. -/
theorem tas_feasible_isOptimal_of_argmax {V : Type*} [Fintype V] [DecidableEq V]
    (p q : PMF V) (δ : ℝ) {n m : V} (hnm : n ≠ m)
    (hm_max : ∀ i ≠ n, (q i).toReal ≤ (q m).toReal) :
    let hmem := tasOptGamma_mem_Icc q δ n
    let hStar := tasTwoPointDist n m hnm (tasOptGamma q δ n) hmem.1 hmem.2
    IsFeasibleCrossEntropy q δ hStar ∧
      ∀ h : PMF V, IsFeasibleCrossEntropy q δ h →
        acceptObjective p h n ≤ acceptObjective p hStar n := by
  refine ⟨tasOptGamma_mem_set_of_argmax q δ hnm hm_max, fun h hh ↦ acceptObjective_mono p ?_⟩
  rw [tasTwoPointDist_toReal_self]
  exact le_csSup (tasOptGamma_set_bddAbove q δ n)
    ⟨⟨ENNReal.toReal_nonneg, h.isProbDist_toProbDist.le_one n⟩, h, rfl, hh⟩

/-- **TAS optimality on any finite vocabulary**: for any finite vocabulary `V`, draft `p`,
verifier `q`, tolerance `δ`, and drafted token `n`, there exists a cross-entropy feasible
distribution `hStar` (either `PMF.pure n` or `tasTwoPointDist`) attaining `(hStar n).toReal =
tasOptGamma q δ n` and maximizing `acceptObjective p · n` among all cross-entropy feasible
distributions. -/
theorem tas_feasible_isOptimal {V : Type*} [Fintype V] [DecidableEq V]
    (p q : PMF V) (δ : ℝ) (n : V) :
    ∃ hStar : PMF V, (hStar n).toReal = tasOptGamma q δ n ∧ IsFeasibleCrossEntropy q δ hStar ∧
      (hStar = PMF.pure n ∨ ∃ (m : V) (hnm : n ≠ m),
        (∀ i ≠ n, (q i).toReal ≤ (q m).toReal) ∧
        hStar = tasTwoPointDist n m hnm (tasOptGamma q δ n)
          (tasOptGamma_mem_Icc q δ n).1 (tasOptGamma_mem_Icc q δ n).2) ∧
      ∀ h : PMF V, IsFeasibleCrossEntropy q δ h →
        acceptObjective p h n ≤ acceptObjective p hStar n := by
  by_cases hne : (Finset.univ.erase n).Nonempty
  · obtain ⟨m, hm_mem, hm_max⟩ := Finset.exists_max_image (Finset.univ.erase n)
      (fun i ↦ (q i).toReal) hne
    have hnm : n ≠ m := (Finset.ne_of_mem_erase hm_mem).symm
    have hm_max' : ∀ i ≠ n, (q i).toReal ≤ (q m).toReal := fun i hi ↦
      hm_max i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
    have hmem := tasOptGamma_mem_Icc q δ n
    obtain ⟨hfeas, hopt⟩ := tas_feasible_isOptimal_of_argmax p q δ hnm hm_max'
    refine ⟨tasTwoPointDist n m hnm (tasOptGamma q δ n) hmem.1 hmem.2,
      tasTwoPointDist_toReal_self _ _ _ _ _ _, hfeas, Or.inr ⟨m, hnm, hm_max', rfl⟩, hopt⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hq_pure : q = PMF.pure n := pmf_eq_pure_of_erase_empty hne q
    have hopt1 : tasOptGamma q δ n = 1 := by
      have hself : ((PMF.pure n) n).toReal ≤ tasOptGamma q δ n := by
        rw [← hq_pure]; exact self_le_tasOptGamma q δ n
      simp only [PMF.pure_apply, ↓reduceIte, ENNReal.toReal_one] at hself
      exact le_antisymm (tasOptGamma_mem_Icc q δ n).2 hself
    refine ⟨PMF.pure n, by simp [hopt1], ?_, Or.inl rfl, fun h _ ↦ ?_⟩
    · rw [← hq_pure]; exact isFeasibleCrossEntropy_self q δ
    · rw [pmf_eq_pure_of_erase_empty hne h]

/-- **TAS full-acceptance criterion**: for all `q : PMF V`, `0 ≤ δ`, and `n : V`,
`PMF.pure n` is cross-entropy feasible iff $\exp(-H_1(q) - \delta) \le q(n)$. -/
theorem tas_one_feasible_iff {V : Type*} [Fintype V] (q : PMF V) {δ : ℝ} (hδ : 0 ≤ δ) (n : V) :
    IsFeasibleCrossEntropy q δ (PMF.pure n) ↔
      Real.exp (-InformationTheory.pmfShannonEntropyReal q - δ) ≤ (q n).toReal := by
  rw [isFeasibleCrossEntropy_iff, InformationTheory.pmfCrossEntropy_pure_left,
    InformationTheory.pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal,
    ← ENNReal.ofReal_add (InformationTheory.pmfShannonEntropyReal_nonneg q) hδ]
  by_cases hqn : q n = 0
  · rw [hqn, ENNReal.log_zero, EReal.neg_bot, EReal.toENNReal_top, top_le_iff, ENNReal.toReal_zero]
    exact ⟨fun htop ↦ absurd htop ENNReal.ofReal_ne_top,
      fun hexp ↦ absurd hexp (not_le_of_gt (Real.exp_pos _))⟩
  · rw [ENNReal.log_pos_real hqn (q.apply_ne_top n), ← EReal.coe_neg, EReal.real_coe_toENNReal]
    have hqn_pos : 0 < (q n).toReal := ENNReal.toReal_pos hqn (q.apply_ne_top n)
    have hsum_nn : 0 ≤ InformationTheory.pmfShannonEntropyReal q + δ :=
      add_nonneg (InformationTheory.pmfShannonEntropyReal_nonneg q) hδ
    rw [ENNReal.ofReal_le_ofReal_iff hsum_nn, ← Real.le_log_iff_exp_le hqn_pos]
    constructor <;> intro h <;> linarith

/-- **TAS unit-threshold characterization**: for all `q : PMF V`, `0 ≤ δ`, and `n : V`,
`tasOptGamma q δ n = 1` iff $\exp(-H_1(q) - \delta) \le q(n)$. -/
theorem tasOptGamma_eq_one_iff {V : Type*} [Fintype V] (q : PMF V) {δ : ℝ} (hδ : 0 ≤ δ) (n : V) :
    tasOptGamma q δ n = 1 ↔
      Real.exp (-InformationTheory.pmfShannonEntropyReal q - δ) ≤ (q n).toReal := by
  let _ : DecidableEq V := Classical.decEq V
  rw [← tas_one_feasible_iff q hδ n]
  constructor
  · intro hopt1
    by_cases hne : (Finset.univ.erase n).Nonempty
    · obtain ⟨m, hm_mem, hm_max⟩ := Finset.exists_max_image (Finset.univ.erase n)
        (fun i ↦ (q i).toReal) hne
      have hnm : n ≠ m := (Finset.ne_of_mem_erase hm_mem).symm
      have hm_max' : ∀ i ≠ n, (q i).toReal ≤ (q m).toReal := fun i hi ↦
        hm_max i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
      have hfeas := tasOptGamma_mem_set_of_argmax q δ hnm hm_max'
      have hmem := tasOptGamma_mem_Icc q δ n
      rwa [tasTwoPointDist_eq_pure_of_one hnm hmem.1 hmem.2 hopt1] at hfeas
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [← pmf_eq_pure_of_erase_empty hne q]
      exact isFeasibleCrossEntropy_self q δ
  · intro hfeas
    exact le_antisymm (tasOptGamma_mem_Icc q δ n).2
      (le_csSup (tasOptGamma_set_bddAbove q δ n)
        ⟨⟨zero_le_one, le_rfl⟩, PMF.pure n, by simp, hfeas⟩)

/-- **Closed-form TAS threshold**: when `m ≠ n` maximizes `q` on `i ≠ n` and
`0 < (q n).toReal < (q m).toReal`, `tasOptGamma q δ n` equals
`min ((pmfShannonEntropyReal q + δ + log (q m).toReal) / log ((q m).toReal / (q n).toReal)) 1`. -/
theorem tasOptGamma_eq_min_ratio {V : Type*} [Fintype V] {q : PMF V} {δ : ℝ} {n m : V}
    (hnm : n ≠ m) (hm_max : ∀ i ≠ n, (q i).toReal ≤ (q m).toReal)
    (hqn_pos : 0 < (q n).toReal) (hqnm : (q n).toReal < (q m).toReal) (hδ : 0 ≤ δ) :
    tasOptGamma q δ n =
      min ((InformationTheory.pmfShannonEntropyReal q + δ + Real.log (q m).toReal) /
        Real.log ((q m).toReal / (q n).toReal)) 1 := by
  classical
  have hqn : q n ≠ 0 := fun h0 ↦ by
    rw [h0, ENNReal.toReal_zero] at hqn_pos; exact lt_irrefl 0 hqn_pos
  have hqm_pos : 0 < (q m).toReal := hqn_pos.trans hqnm
  have hqm : q m ≠ 0 := fun h0 ↦ by
    rw [h0, ENNReal.toReal_zero] at hqm_pos; exact lt_irrefl 0 hqm_pos
  have hden_pos : 0 < Real.log ((q m).toReal / (q n).toReal) :=
    Real.log_pos ((one_lt_div hqn_pos).mpr hqnm)
  have hlog_eq : -Real.log (q n).toReal - (-Real.log (q m).toReal) =
      Real.log ((q m).toReal / (q n).toReal) := by
    rw [Real.log_div hqm_pos.ne' hqn_pos.ne']; ring
  let R : ℝ := (InformationTheory.pmfShannonEntropyReal q + δ + Real.log (q m).toReal) /
    Real.log ((q m).toReal / (q n).toReal)
  have hset_eq :
      {γ ∈ Set.Icc (0 : ℝ) 1 | ∃ h : PMF V, (h n).toReal = γ ∧ IsFeasibleCrossEntropy q δ h} =
        Set.Icc (0 : ℝ) (min R 1) := by
    rw [tasOptGamma_set_eq_of_pos δ hnm hm_max hqn hqm, max_eq_left hδ]
    ext γ; simp only [mem_inter_iff, mem_Icc, mem_preimage, mem_Iic]
    constructor
    · rintro ⟨⟨h0, h1⟩, hle⟩
      refine ⟨h0, le_min ?_ h1⟩
      rw [le_div_iff₀ hden_pos, ← hlog_eq]
      linarith
    · rintro ⟨h0, hle⟩
      refine ⟨⟨h0, hle.trans (min_le_right _ _)⟩, ?_⟩
      have hleR := (le_div_iff₀ hden_pos).1 (hle.trans (min_le_left _ _))
      rw [← hlog_eq] at hleR
      linarith
  have hself_mem : (q n).toReal ∈ Set.Icc (0 : ℝ) (min R 1) := by
    rw [← hset_eq]
    exact ⟨⟨ENNReal.toReal_nonneg, q.isProbDist_toProbDist.le_one n⟩,
      q, rfl, isFeasibleCrossEntropy_self q δ⟩
  rw [tasOptGamma_def, hset_eq, csSup_Icc (hself_mem.1.trans hself_mem.2)]

end TasOptimization

/-! ### Corollary 5: Cactus quadratic approximation and closed-form threshold -/

section CactusSolution

/-- Scalar binary KL divergence profile along the proportional family. -/
noncomputable def bernoulliKL (q0 γ : ℝ) : ℝ :=
  propProfileReal q0 (fun t ↦ t * Real.log t) γ

/-- Definitional unfolding of `bernoulliKL`. -/
theorem bernoulliKL_def (q0 γ : ℝ) :
    bernoulliKL q0 γ = propProfileReal q0 (fun t ↦ t * Real.log t) γ := rfl

/-- Explicit binary KL formula on `(0, 1)`. -/
theorem bernoulliKL_eq {q0 : ℝ} (hq0 : 0 < q0) (hq1 : q0 < 1) (γ : ℝ) :
    bernoulliKL q0 γ =
      γ * Real.log (γ / q0) + (1 - γ) * Real.log ((1 - γ) / (1 - q0)) := by
  have h1 : 1 - q0 ≠ 0 := (sub_pos.mpr hq1).ne'
  rw [bernoulliKL_def, propProfileReal_def]
  field_simp [hq0.ne', h1]

/-- Normalization `bernoulliKL q0 q0 = 0` for `q0 ∈ (0, 1)`. -/
@[simp, grind =]
theorem bernoulliKL_self {q0 : ℝ} (hq0 : 0 < q0) (hq1 : q0 < 1) :
    bernoulliKL q0 q0 = 0 :=
  propProfileReal_self (by simp) hq0 hq1

/-- Second-order Taylor approximation `(γ - q0)^2 / (2 * q0 * (1 - q0))` of `bernoulliKL`. -/
noncomputable def bernoulliKLTaylor2 (q0 γ : ℝ) : ℝ :=
  (γ - q0) ^ 2 / (2 * q0 * (1 - q0))

/-- Definitional unfolding of `bernoulliKLTaylor2`. -/
theorem bernoulliKLTaylor2_def (q0 γ : ℝ) :
    bernoulliKLTaylor2 q0 γ = (γ - q0) ^ 2 / (2 * q0 * (1 - q0)) := rfl

/-- Normalization `bernoulliKLTaylor2 q0 q0 = 0`. -/
@[simp, grind =]
theorem bernoulliKLTaylor2_self (q0 : ℝ) : bernoulliKLTaylor2 q0 q0 = 0 := by
  simp [bernoulliKLTaylor2_def]

/-- Unclamped Cactus quadratic root $q_0 + \sqrt{2 \delta q_0 (1 - q_0)}$. -/
noncomputable def cactusGammaRaw (q0 δ : ℝ) : ℝ :=
  q0 + Real.sqrt (2 * δ * q0 * (1 - q0))

/-- Definitional unfolding of `cactusGammaRaw`. -/
theorem cactusGammaRaw_def (q0 δ : ℝ) :
    cactusGammaRaw q0 δ = q0 + Real.sqrt (2 * δ * q0 * (1 - q0)) := rfl

/-- `cactusGammaRaw q0 δ` is always at least `q0`. -/
theorem self_le_cactusGammaRaw (q0 δ : ℝ) : q0 ≤ cactusGammaRaw q0 δ := by
  rw [cactusGammaRaw_def]; exact le_add_of_nonneg_right (Real.sqrt_nonneg _)

/-- At `δ = 0`, `cactusGammaRaw q0 0 = q0`. -/
@[simp, grind =]
theorem cactusGammaRaw_zero_right (q0 : ℝ) : cactusGammaRaw q0 0 = q0 := by
  simp [cactusGammaRaw_def]

/-- Clamped Cactus probability threshold $\min\{q(n) + \sqrt{2 \delta q(n)(1 - q(n))}, 1\}$. -/
noncomputable def cactusGamma {V : Type*} (q : PMF V) (δ : ℝ) (n : V) : ℝ :=
  min (cactusGammaRaw (q n).toReal δ) 1

/-- Definitional unfolding of `cactusGamma`. -/
theorem cactusGamma_def {V : Type*} (q : PMF V) (δ : ℝ) (n : V) :
    cactusGamma q δ n = min (cactusGammaRaw (q n).toReal δ) 1 := rfl

/-- Bounds `cactusGamma q δ n ∈ [(q n).toReal, 1]`. -/
theorem cactusGamma_mem_Icc {V : Type*} (q : PMF V) (δ : ℝ) (n : V) :
    cactusGamma q δ n ∈ Set.Icc (q n).toReal 1 :=
  ⟨le_min (self_le_cactusGammaRaw _ _)
      ((ENNReal.toReal_mono ENNReal.one_ne_top (q.coe_le_one n)).trans_eq ENNReal.toReal_one),
    min_le_right _ _⟩

/-- Clipping `cactusGammaRaw` into `[(q n).toReal, 1]` yields `cactusGamma`. -/
theorem cactusGamma_eq_max_min {V : Type*} (q : PMF V) (δ : ℝ) (n : V) :
    max (q n).toReal (min (cactusGammaRaw (q n).toReal δ) 1) = cactusGamma q δ n :=
  max_eq_right (cactusGamma_mem_Icc q δ n).1

/-- Cactus target distribution `propDist q n (cactusGamma q δ n)`. -/
noncomputable def cactusDist {V : Type*} [Fintype V] [DecidableEq V]
    (q : PMF V) (δ : ℝ) (n : V) : PMF V :=
  propDist q n (cactusGamma q δ n)

/-- Definitional unfolding of `cactusDist`. -/
theorem cactusDist_def {V : Type*} [Fintype V] [DecidableEq V] (q : PMF V) (δ : ℝ) (n : V) :
    cactusDist q δ n = propDist q n (cactusGamma q δ n) := rfl

/-- At `δ = 0`, `cactusDist q 0 n` recovers `q`. -/
@[simp, grind =]
theorem cactusDist_zero {V : Type*} [Fintype V] [DecidableEq V] (q : PMF V) (n : V) :
    cactusDist q 0 n = q := by
  rw [cactusDist_def, cactusGamma_def, cactusGammaRaw_zero_right,
    min_eq_left ((ENNReal.toReal_mono ENNReal.one_ne_top (q.coe_le_one n)).trans_eq
      ENNReal.toReal_one),
    propDist_self_prob]

/-- Mass of `cactusDist q δ n` at the drafted token `n` when `(q n).toReal < 1`. -/
theorem cactusDist_toReal_self {V : Type*} [Fintype V] [DecidableEq V]
    (q : PMF V) (δ : ℝ) {n : V} (hqn : (q n).toReal < 1) :
    (cactusDist q δ n n).toReal = cactusGamma q δ n := by
  have hmem := cactusGamma_mem_Icc q δ n
  exact propDist_toReal_self (ENNReal.toReal_nonneg.trans hmem.1) hmem.2 hqn

/-- Mass of `cactusDist q δ n` at tokens `i ≠ n` when `(q n).toReal < 1`. -/
theorem cactusDist_toReal_ne {V : Type*} [Fintype V] [DecidableEq V]
    (q : PMF V) (δ : ℝ) {n i : V} (hqn : (q n).toReal < 1) (hi : i ≠ n) :
    (cactusDist q δ n i).toReal =
      ((1 - cactusGamma q δ n) / (1 - (q n).toReal)) * (q i).toReal := by
  have hmem := cactusGamma_mem_Icc q δ n
  exact propDist_toReal_ne (ENNReal.toReal_nonneg.trans hmem.1) hmem.2 hqn hi

/-- Support containment `(cactusDist q δ n).support ⊆ q.support` when `0 < (q n).toReal` or
`δ = 0`. -/
theorem cactusDist_support_subset {V : Type*} [Fintype V] [DecidableEq V]
    {q : PMF V} {δ : ℝ} {n : V} (h : 0 < (q n).toReal ∨ δ = 0) :
    (cactusDist q δ n).support ⊆ q.support := by
  rcases h with hq0 | rfl
  · exact propDist_support_subset (Or.inl hq0)
  · rw [cactusDist_zero]

private noncomputable def bernoulliKLDeriv (q0 γ : ℝ) : ℝ :=
  Real.log (γ / q0) - Real.log ((1 - γ) / (1 - q0))

private lemma hasDerivAt_bernoulliKLDeriv {q0 γ : ℝ} (hq0 : 0 < q0) (hq1 : q0 < 1)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    HasDerivAt (bernoulliKLDeriv q0) (γ * (1 - γ))⁻¹ γ := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have h1q : 0 < 1 - q0 := sub_pos.mpr hq1
  have hL : HasDerivAt (fun t ↦ Real.log (t / q0)) ((1 / q0) / (γ / q0)) γ :=
    ((hasDerivAt_id' γ).div_const q0).log (div_pos hγ0 hq0).ne'
  have h1 : HasDerivAt (fun t : ℝ ↦ (1 - t) / (1 - q0)) ((-1) / (1 - q0)) γ := by
    simpa using ((hasDerivAt_id' γ).const_sub 1).div_const (1 - q0)
  have hR : HasDerivAt (fun t ↦ Real.log ((1 - t) / (1 - q0)))
      (((-1) / (1 - q0)) / ((1 - γ) / (1 - q0))) γ :=
    h1.log (div_pos h1γ h1q).ne'
  have hsub : HasDerivAt (bernoulliKLDeriv q0)
      ((1 / q0) / (γ / q0) - ((-1) / (1 - q0)) / ((1 - γ) / (1 - q0))) γ := hL.sub hR
  have hid : (1 / q0) / (γ / q0) - ((-1) / (1 - q0)) / ((1 - γ) / (1 - q0)) =
      (γ * (1 - γ))⁻¹ := by
    have hA : (1 / q0) / (γ / q0) = γ⁻¹ := by field_simp [hq0.ne', hγ0.ne']
    have hB : ((-1) / (1 - q0)) / ((1 - γ) / (1 - q0)) = -(1 - γ)⁻¹ := by
      field_simp [h1q.ne', h1γ.ne']
    rw [hA, hB]; field_simp [hγ0.ne', h1γ.ne']; ring
  exact hid ▸ hsub

/-- First derivative of `bernoulliKL q0` on `(0, 1)`. -/
theorem hasDerivAt_bernoulliKL {q0 γ : ℝ} (hq0 : 0 < q0) (hq1 : q0 < 1)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    HasDerivAt (bernoulliKL q0) (Real.log (γ / q0) - Real.log ((1 - γ) / (1 - q0))) γ := by
  have hfun : bernoulliKL q0 =
      fun t ↦ t * Real.log (t / q0) + (1 - t) * Real.log ((1 - t) / (1 - q0)) :=
    funext (bernoulliKL_eq hq0 hq1)
  rw [hfun]
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have h1q : 0 < 1 - q0 := sub_pos.mpr hq1
  have hL : HasDerivAt (fun t ↦ t * Real.log (t / q0))
      (1 * Real.log (γ / q0) + γ * ((1 / q0) / (γ / q0))) γ :=
    (hasDerivAt_id' γ).mul (((hasDerivAt_id' γ).div_const q0).log (div_pos hγ0 hq0).ne')
  have h1sub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) γ := by
    simpa using (hasDerivAt_id' γ).const_sub 1
  have hR : HasDerivAt (fun t ↦ (1 - t) * Real.log ((1 - t) / (1 - q0)))
      ((-1) * Real.log ((1 - γ) / (1 - q0)) +
        (1 - γ) * (((-1) / (1 - q0)) / ((1 - γ) / (1 - q0)))) γ :=
    h1sub.mul ((h1sub.div_const (1 - q0)).log (div_pos h1γ h1q).ne')
  have hid : (1 * Real.log (γ / q0) + γ * ((1 / q0) / (γ / q0))) +
      ((-1) * Real.log ((1 - γ) / (1 - q0)) +
        (1 - γ) * (((-1) / (1 - q0)) / ((1 - γ) / (1 - q0)))) =
      Real.log (γ / q0) - Real.log ((1 - γ) / (1 - q0)) := by
    have hA : γ * ((1 / q0) / (γ / q0)) = 1 := by field_simp [hq0.ne', hγ0.ne']
    have hB : (1 - γ) * (((-1) / (1 - q0)) / ((1 - γ) / (1 - q0))) = -1 := by
      field_simp [h1q.ne', h1γ.ne']
    rw [hA, hB]; ring
  exact hid ▸ hL.add hR

/-- Pointwise `deriv (bernoulliKL q0)` on `(0, 1)`. -/
theorem deriv_bernoulliKL {q0 γ : ℝ} (hq0 : 0 < q0) (hq1 : q0 < 1)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    deriv (bernoulliKL q0) γ = Real.log (γ / q0) - Real.log ((1 - γ) / (1 - q0)) :=
  (hasDerivAt_bernoulliKL hq0 hq1 hγ0 hγ1).deriv

/-- Vanishing first derivative `deriv (bernoulliKL q0) q0 = 0` at `q0 ∈ (0, 1)`. -/
@[simp, grind =]
theorem deriv_bernoulliKL_self {q0 : ℝ} (hq0 : 0 < q0) (hq1 : q0 < 1) :
    deriv (bernoulliKL q0) q0 = 0 := by
  rw [deriv_bernoulliKL hq0 hq1 hq0 hq1, div_self hq0.ne', div_self (sub_pos.mpr hq1).ne',
    Real.log_one, sub_self]

/-- Second derivative of `bernoulliKL q0` on `(0, 1)`:
`(deriv (bernoulliKL q0))'(γ) = (γ * (1 - γ))⁻¹`. -/
theorem hasDerivAt_bernoulliKL_deriv {q0 γ : ℝ} (hq0 : 0 < q0) (hq1 : q0 < 1)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    HasDerivAt (deriv (bernoulliKL q0)) (γ * (1 - γ))⁻¹ γ := by
  refine (hasDerivAt_bernoulliKLDeriv hq0 hq1 hγ0 hγ1).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hγ0 hγ1] with t ht
  exact deriv_bernoulliKL hq0 hq1 ht.1 ht.2

/-- Pointwise second derivative `deriv (deriv (bernoulliKL q0)) γ = (γ * (1 - γ))⁻¹` on
`(0, 1)`. -/
theorem deriv_bernoulliKL_deriv {q0 γ : ℝ} (hq0 : 0 < q0) (hq1 : q0 < 1)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    deriv (deriv (bernoulliKL q0)) γ = (γ * (1 - γ))⁻¹ :=
  (hasDerivAt_bernoulliKL_deriv hq0 hq1 hγ0 hγ1).deriv

/-- Second derivative at `q0 ∈ (0, 1)`: `(q0 * (1 - q0))⁻¹`. -/
@[simp, grind =]
theorem deriv_bernoulliKL_deriv_self {q0 : ℝ} (hq0 : 0 < q0) (hq1 : q0 < 1) :
    deriv (deriv (bernoulliKL q0)) q0 = (q0 * (1 - q0))⁻¹ :=
  deriv_bernoulliKL_deriv hq0 hq1 hq0 hq1

/-- Third derivative of `bernoulliKL q0` on `(0, 1)`:
`-(1 - 2 * γ) / (γ ^ 2 * (1 - γ) ^ 2)`. -/
theorem hasDerivAt_bernoulliKL_deriv2 {q0 γ : ℝ} (hq0 : 0 < q0) (hq1 : q0 < 1)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    HasDerivAt (deriv (deriv (bernoulliKL q0))) (-(1 - 2 * γ) / (γ ^ 2 * (1 - γ) ^ 2)) γ := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) γ := by
    simpa using (hasDerivAt_id' γ).const_sub 1
  have hmul : HasDerivAt (fun t : ℝ ↦ t * (1 - t)) (1 - 2 * γ) γ := by
    have h := (hasDerivAt_id' γ).mul hsub
    have hid : 1 * (1 - γ) + γ * (-1) = 1 - 2 * γ := by ring
    exact hid ▸ h
  have hinv := hmul.inv (mul_pos hγ0 h1γ).ne'
  have hid2 : -(1 - 2 * γ) / (γ * (1 - γ)) ^ 2 = -(1 - 2 * γ) / (γ ^ 2 * (1 - γ) ^ 2) := by
    ring
  have hbase : HasDerivAt (fun t : ℝ ↦ (t * (1 - t))⁻¹)
      (-(1 - 2 * γ) / (γ ^ 2 * (1 - γ) ^ 2)) γ := hid2 ▸ hinv
  refine hbase.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hγ0 hγ1] with t ht
  exact deriv_bernoulliKL_deriv hq0 hq1 ht.1 ht.2

/-- The second-order Taylor polynomial of `bernoulliKL q0` at `q0 ∈ (0, 1)` equals
`bernoulliKLTaylor2 q0 γ`. -/
theorem bernoulliKL_taylor2_eq {q0 : ℝ} (hq0 : 0 < q0) (hq1 : q0 < 1) (γ : ℝ) :
    bernoulliKL q0 q0 + deriv (bernoulliKL q0) q0 * (γ - q0) +
        deriv (deriv (bernoulliKL q0)) q0 / 2 * (γ - q0) ^ 2 =
      bernoulliKLTaylor2 q0 γ := by
  rw [bernoulliKL_self hq0 hq1, deriv_bernoulliKL_self hq0 hq1,
    deriv_bernoulliKL_deriv_self hq0 hq1, bernoulliKLTaylor2_def]
  field_simp [hq0.ne', (sub_pos.mpr hq1).ne']
  ring

/-- Quadratic root equivalence: for `0 < q0 < 1`, `0 ≤ δ`, and `q0 ≤ γ`,
`bernoulliKLTaylor2 q0 γ = δ ↔ γ = cactusGammaRaw q0 δ`. -/
theorem bernoulliKLTaylor2_eq_iff {q0 δ γ : ℝ} (hq0 : 0 < q0) (hq1 : q0 < 1)
    (hδ : 0 ≤ δ) (hγ : q0 ≤ γ) :
    bernoulliKLTaylor2 q0 γ = δ ↔ γ = cactusGammaRaw q0 δ := by
  have hd : 0 < 2 * q0 * (1 - q0) := mul_pos (mul_pos two_pos hq0) (sub_pos.mpr hq1)
  rw [bernoulliKLTaylor2_def, cactusGammaRaw_def, div_eq_iff hd.ne']
  constructor
  · intro heq
    have hsqrt : γ - q0 = Real.sqrt (2 * δ * q0 * (1 - q0)) := by
      rw [← Real.sqrt_sq (sub_nonneg.mpr hγ), heq]; ring_nf
    linarith
  · intro heq
    have hsub : γ - q0 = Real.sqrt (2 * δ * q0 * (1 - q0)) := by linarith
    rw [hsub, Real.sq_sqrt (mul_nonneg (mul_nonneg (mul_nonneg two_pos.le hδ) hq0.le)
      (sub_pos.mpr hq1).le)]
    ring

/-- The unclamped root `cactusGammaRaw q0 δ` solves `bernoulliKLTaylor2 q0 γ = δ` whenever
`0 < q0 < 1` and `0 ≤ δ`. -/
theorem bernoulliKLTaylor2_cactusGammaRaw {q0 δ : ℝ} (hq0 : 0 < q0) (hq1 : q0 < 1) (hδ : 0 ≤ δ) :
    bernoulliKLTaylor2 q0 (cactusGammaRaw q0 δ) = δ :=
  (bernoulliKLTaylor2_eq_iff hq0 hq1 hδ (self_le_cactusGammaRaw q0 δ)).mpr rfl

end CactusSolution

/-! ### Conservativeness of Cactus in the low-probability regime -/

section CactusConservativeness

/-- Strict Taylor upper bound: for `0 < q0` and `q0 < γ ≤ 1 / 2`,
`bernoulliKL q0 γ < bernoulliKLTaylor2 q0 γ`. -/
theorem bernoulliKL_lt_taylor2 {q0 γ : ℝ} (hq0 : 0 < q0)
    (hγ : γ ∈ Set.Icc q0 (1 / 2)) (hgt : q0 < γ) :
    bernoulliKL q0 γ < bernoulliKLTaylor2 q0 γ := by
  have hq_lt : q0 < 1 / 2 := hgt.trans_le hγ.2
  have hq1 : q0 < 1 := hq_lt.trans (by norm_num)
  have h1q : 0 < 1 - q0 := sub_pos.mpr hq1
  let g : ℝ → ℝ := fun t ↦ bernoulliKLTaylor2 q0 t - bernoulliKL q0 t
  let g' : ℝ → ℝ := fun t ↦ (t - q0) / (q0 * (1 - q0)) - bernoulliKLDeriv q0 t
  have hpos_Icc : ∀ t ∈ Set.Icc q0 (1 / 2 : ℝ), 0 < t ∧ t < 1 := fun t ht ↦
    ⟨hq0.trans_le ht.1, ht.2.trans_lt (by norm_num)⟩
  have hg'_cont : ContinuousOn g' (Set.Icc q0 (1 / 2)) := by
    refine ContinuousOn.sub ((continuousOn_id.sub continuousOn_const).div_const _)
      (ContinuousOn.sub (ContinuousOn.log (continuousOn_id.div_const _) fun t ht ↦
        (div_pos (hpos_Icc t ht).1 hq0).ne')
      (ContinuousOn.log ((continuousOn_const.sub continuousOn_id).div_const _) fun t ht ↦
        (div_pos (sub_pos.mpr (hpos_Icc t ht).2) h1q).ne'))
  have hg'_deriv : ∀ t ∈ interior (Set.Icc q0 (1 / 2)),
      HasDerivAt g' ((q0 * (1 - q0))⁻¹ - (t * (1 - t))⁻¹) t := fun t ht ↦ by
    rw [interior_Icc] at ht
    have ht_pos := (hpos_Icc t ⟨ht.1.le, ht.2.le⟩).1
    have ht_lt1 := (hpos_Icc t ⟨ht.1.le, ht.2.le⟩).2
    have hL : HasDerivAt (fun x : ℝ ↦ (x - q0) / (q0 * (1 - q0))) (q0 * (1 - q0))⁻¹ t := by
      simpa [div_eq_mul_inv] using ((hasDerivAt_id' t).sub_const q0).div_const (q0 * (1 - q0))
    exact hL.sub (hasDerivAt_bernoulliKLDeriv hq0 hq1 ht_pos ht_lt1)
  have hg'_mono : StrictMonoOn g' (Set.Icc q0 (1 / 2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc q0 (1 / 2)) hg'_cont fun t ht ↦ ?_
    rw [(hg'_deriv t ht).deriv]; rw [interior_Icc] at ht
    have hdiff : t * (1 - t) - q0 * (1 - q0) = (t - q0) * (1 - t - q0) := by ring
    exact sub_pos.mpr (inv_strictAnti₀ (mul_pos hq0 h1q)
      (by rw [← sub_pos, hdiff]; exact mul_pos (sub_pos.mpr ht.1) (by linarith [ht.2])))
  have hg'_q0 : g' q0 = 0 := by simp [g', bernoulliKLDeriv, div_self hq0.ne', div_self h1q.ne']
  have hg_cont : ContinuousOn g (Set.Icc q0 (1 / 2)) := by
    refine ContinuousOn.sub ((continuousOn_id.sub continuousOn_const).pow 2 |>.div_const _) ?_
    rw [show bernoulliKL q0 = fun t ↦ t * Real.log (t / q0) +
      (1 - t) * Real.log ((1 - t) / (1 - q0)) from funext (bernoulliKL_eq hq0 hq1)]
    exact (continuousOn_id.mul (ContinuousOn.log (continuousOn_id.div_const _) fun t ht ↦
        (div_pos (hpos_Icc t ht).1 hq0).ne')).add
      ((continuousOn_const.sub continuousOn_id).mul
        (ContinuousOn.log ((continuousOn_const.sub continuousOn_id).div_const _) fun t ht ↦
          (div_pos (sub_pos.mpr (hpos_Icc t ht).2) h1q).ne'))
  have hg_deriv : ∀ t ∈ interior (Set.Icc q0 (1 / 2)), HasDerivAt g (g' t) t := fun t ht ↦ by
    rw [interior_Icc] at ht
    have hL : HasDerivAt (bernoulliKLTaylor2 q0) ((t - q0) / (q0 * (1 - q0))) t := by
      have hfun2 : bernoulliKLTaylor2 q0 = fun x ↦ (x - q0) * (x - q0) / (2 * q0 * (1 - q0)) :=
        funext fun x ↦ by rw [bernoulliKLTaylor2_def, sq]
      have hsq : HasDerivAt (fun x : ℝ ↦ (x - q0) * (x - q0)) (1 * (t - q0) + (t - q0) * 1) t :=
        ((hasDerivAt_id' t).sub_const q0).mul ((hasDerivAt_id' t).sub_const q0)
      have hid : (1 * (t - q0) + (t - q0) * 1) / (2 * q0 * (1 - q0)) =
          (t - q0) / (q0 * (1 - q0)) := by field_simp [hq0.ne', h1q.ne']; ring
      rw [hfun2]; exact hid ▸ hsq.div_const (2 * q0 * (1 - q0))
    exact hL.sub (hasDerivAt_bernoulliKL hq0 hq1
      (hpos_Icc t ⟨ht.1.le, ht.2.le⟩).1 (hpos_Icc t ⟨ht.1.le, ht.2.le⟩).2)
  have hg_mono : StrictMonoOn g (Set.Icc q0 (1 / 2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc q0 (1 / 2)) hg_cont fun t ht ↦ ?_
    rw [(hg_deriv t ht).deriv]; rw [interior_Icc] at ht
    rw [← hg'_q0]; exact hg'_mono ⟨le_rfl, hq_lt.le⟩ ⟨ht.1.le, ht.2.le⟩ ht.1
  have hg_q0 : g q0 = 0 := by simp [g, hq0, hq1]
  have hg_pos := hg_mono ⟨le_rfl, hq_lt.le⟩ hγ hgt
  rw [hg_q0] at hg_pos; exact sub_pos.mp hg_pos

/-- Non-strict Taylor upper bound: for `0 < q0 ≤ 1 / 2` and `γ ∈ [q0, 1 / 2]`,
`bernoulliKL q0 γ ≤ bernoulliKLTaylor2 q0 γ`. -/
theorem bernoulliKL_le_taylor2 {q0 γ : ℝ} (hq0 : 0 < q0) (hq12 : q0 ≤ 1 / 2)
    (hγ : γ ∈ Set.Icc q0 (1 / 2)) :
    bernoulliKL q0 γ ≤ bernoulliKLTaylor2 q0 γ := by
  rcases eq_or_lt_of_le hγ.1 with rfl | hgt
  · simp [hq0, hq12.trans_lt (by norm_num : (1 / 2 : ℝ) < 1)]
  · exact (bernoulliKL_lt_taylor2 hq0 hγ hgt).le

/-- Equivalence characterizing when the Cactus quadratic root lies in `[q0, 1 / 2]`. -/
theorem cactusGammaRaw_le_half_iff {q0 δ : ℝ} (hq0 : 0 < q0) (hq12 : q0 ≤ 1 / 2) (hδ : 0 ≤ δ) :
    cactusGammaRaw q0 δ ≤ 1 / 2 ↔ δ ≤ (1 / 2 - q0) ^ 2 / (2 * q0 * (1 - q0)) := by
  have hq1 : q0 < 1 := hq12.trans_lt (by norm_num)
  have hd : 0 < 2 * q0 * (1 - q0) := mul_pos (mul_pos two_pos hq0) (sub_pos.mpr hq1)
  have hrad : 0 ≤ 2 * δ * q0 * (1 - q0) :=
    mul_nonneg (mul_nonneg (mul_nonneg two_pos.le hδ) hq0.le) (sub_pos.mpr hq1).le
  rw [cactusGammaRaw_def, le_div_iff₀ hd]
  constructor
  · intro hle
    have hpow := pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith :
      Real.sqrt (2 * δ * q0 * (1 - q0)) ≤ 1 / 2 - q0) 2
    rw [Real.sq_sqrt hrad] at hpow; linarith
  · intro hle
    have hsq : Real.sqrt (2 * δ * q0 * (1 - q0)) ≤ Real.sqrt ((1 / 2 - q0) ^ 2) :=
      Real.sqrt_le_sqrt (by linarith)
    rw [Real.sqrt_sq (sub_nonneg.mpr hq12)] at hsq; linarith

/-- **Conservativeness of Cactus under the approximate-root bound**: when `0 < (q n).toReal`,
`0 ≤ δ`, and `cactusGammaRaw (q n).toReal δ ≤ 1 / 2`, the Cactus distribution satisfies the
KL-divergence constraint `≤ ENNReal.ofReal δ` (strictly when `0 < δ`) and
`cactusGamma q δ n ≤ optGamma ...` (strictly when `0 < δ`). -/
theorem cactus_conservative_of_approx_le_half {V : Type*} [Fintype V] [DecidableEq V]
    (q : PMF V) (n : V) {δ : ℝ} (hδ : 0 ≤ δ) (hq0 : 0 < (q n).toReal)
    (hhat : cactusGammaRaw (q n).toReal δ ≤ 1 / 2) :
    IsFeasibleDiv q (fun t ↦ t * Real.log t) δ (cactusDist q δ n) ∧
      cactusGamma q δ n ≤ optGamma q (fun t ↦ t * Real.log t) δ n ∧
      (0 < δ →
        InformationTheory.pmfFDiv (fun t ↦ t * Real.log t) (cactusDist q δ n) q <
            ENNReal.ofReal δ ∧
          cactusGamma q δ n < optGamma q (fun t ↦ t * Real.log t) δ n) := by
  let f : ℝ → ℝ := fun t ↦ t * Real.log t
  have hf_cvx : ConvexOn ℝ (Set.Ioi (0 : ℝ)) f :=
    convexOn_mul_log.subset (Ioi_subset_Ici le_rfl) (convex_Ioi (0 : ℝ))
  have hf1 : f 1 = 0 := by simp [f]
  have hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := by
    simpa [f] using (Real.continuous_mul_log.continuousAt (x := 0)).tendsto.mono_left
      nhdsWithin_le_nhds
  have hq12 : (q n).toReal ≤ 1 / 2 := (self_le_cactusGammaRaw _ _).trans hhat
  have hq1 : (q n).toReal < 1 := hq12.trans_lt (by norm_num)
  have hhat_lt1 : cactusGammaRaw (q n).toReal δ < 1 := hhat.trans_lt (by norm_num)
  have hcg_eq : cactusGamma q δ n = cactusGammaRaw (q n).toReal δ := min_eq_left hhat_lt1.le
  have hcg_mem : cactusGamma q δ n ∈ Set.Icc (q n).toReal (1 / 2) :=
    ⟨(cactusGamma_mem_Icc q δ n).1, hcg_eq ▸ hhat⟩
  have hkl_le : bernoulliKL (q n).toReal (cactusGamma q δ n) ≤ δ :=
    (bernoulliKL_le_taylor2 hq0 hq12 hcg_mem).trans_eq
      (by rw [hcg_eq, bernoulliKLTaylor2_cactusGammaRaw hq0 hq1 hδ])
  have hdiv_eq : InformationTheory.pmfFDiv f (cactusDist q δ n) q =
      ENNReal.ofReal (bernoulliKL (q n).toReal (cactusGamma q δ n)) := by
    rw [cactusDist_def]
    exact pmfFDiv_propDist_eq_ofReal_of_tendsto hf_cvx hf1 hcont0 hq0 hq1
      ⟨ENNReal.toReal_nonneg.trans hcg_mem.1, (cactusGamma_mem_Icc q δ n).2⟩
  have hfeas : IsFeasibleDiv q f δ (cactusDist q δ n) := by
    rw [isFeasibleDiv_iff, hdiv_eq]; exact ENNReal.ofReal_le_ofReal hkl_le
  have hle_opt : cactusGamma q δ n ≤ optGamma q f δ n := by
    rw [optGamma_def]
    exact le_csSup ⟨1, fun _ hγ ↦ hγ.1.2⟩
      ⟨cactusGamma_mem_Icc q δ n, by rwa [cactusDist_def] at hfeas⟩
  refine ⟨hfeas, hle_opt, fun hδ_pos ↦ ?_⟩
  have hgt : (q n).toReal < cactusGamma q δ n := by
    rw [hcg_eq, cactusGammaRaw_def]
    exact lt_add_of_pos_right _ (Real.sqrt_pos.mpr
      (mul_pos (mul_pos (mul_pos two_pos hδ_pos) hq0) (sub_pos.mpr hq1)))
  have hkl_lt : bernoulliKL (q n).toReal (cactusGamma q δ n) < δ :=
    (bernoulliKL_lt_taylor2 hq0 hcg_mem hgt).trans_eq
      (by rw [hcg_eq, bernoulliKLTaylor2_cactusGammaRaw hq0 hq1 hδ])
  have hdiv_lt : InformationTheory.pmfFDiv f (cactusDist q δ n) q < ENNReal.ofReal δ := by
    rw [hdiv_eq]; exact (ENNReal.ofReal_lt_ofReal_iff hδ_pos).mpr hkl_lt
  have hlt_opt : cactusGamma q δ n < optGamma q f δ n := by
    refine lt_of_le_of_ne hle_opt fun heq ↦ ?_
    have hopt_lt1 : optGamma q f δ n < 1 := heq ▸ hcg_eq ▸ hhat_lt1
    have hroot := propProfileReal_optGamma_eq hf_cvx hf1 hq0 hδ hopt_lt1
    change bernoulliKL (q n).toReal (optGamma q f δ n) = δ at hroot
    rw [← heq] at hroot; linarith
  exact ⟨hdiv_lt, hlt_opt⟩

/-- **Conservativeness of Cactus**: when `0 ≤ δ` and the exact optimal threshold satisfies
`optGamma q (fun t ↦ t * Real.log t) δ n ≤ 1 / 2`, the Cactus approximation always satisfies
`D_KL(cactusDist q δ n ‖ q) ≤ δ` and `cactusGamma q δ n ≤ optGamma q ... δ n` (with strict
inequalities whenever `0 < (q n).toReal` and `0 < δ`). -/
theorem cactus_conservative {V : Type*} [Fintype V] [DecidableEq V]
    (q : PMF V) (n : V) {δ : ℝ} (hδ : 0 ≤ δ)
    (hopt : optGamma q (fun t ↦ t * Real.log t) δ n ≤ 1 / 2) :
    IsFeasibleDiv q (fun t ↦ t * Real.log t) δ (cactusDist q δ n) ∧
      cactusGamma q δ n ≤ optGamma q (fun t ↦ t * Real.log t) δ n ∧
      (0 < (q n).toReal → 0 < δ →
        InformationTheory.pmfFDiv (fun t ↦ t * Real.log t) (cactusDist q δ n) q <
            ENNReal.ofReal δ ∧
          cactusGamma q δ n < optGamma q (fun t ↦ t * Real.log t) δ n) := by
  let f : ℝ → ℝ := fun t ↦ t * Real.log t
  have hf_cvx : ConvexOn ℝ (Set.Ioi (0 : ℝ)) f :=
    convexOn_mul_log.subset (Ioi_subset_Ici le_rfl) (convex_Ioi (0 : ℝ))
  have hf1 : f 1 = 0 := by simp [f]
  rcases (ENNReal.toReal_nonneg (a := q n)).eq_or_lt with hq0_eq | hq0_pos
  · have hcg0 : cactusGamma q δ n = 0 := by
      rw [cactusGamma_def, cactusGammaRaw_def, ← hq0_eq]; simp
    have hcact_q : cactusDist q δ n = q := by
      rw [cactusDist_def, hcg0, hq0_eq, propDist_self_prob]
    refine ⟨?_, ?_, fun hpos _ ↦ absurd hpos (by linarith [hq0_eq])⟩
    · rw [hcact_q]; exact isFeasibleDiv_self q hf1 δ
    · rw [hcg0, hq0_eq]; exact (optGamma_mem_Icc hf1 q δ n).1
  · rcases hδ.eq_or_lt with rfl | hδ_pos
    · have hcact_q : cactusDist q 0 n = q := cactusDist_zero q n
      have hcg_eq : cactusGamma q 0 n = (q n).toReal := by
        rw [cactusGamma_def, cactusGammaRaw_zero_right,
          min_eq_left ((ENNReal.toReal_mono ENNReal.one_ne_top (q.coe_le_one n)).trans_eq
            ENNReal.toReal_one)]
      refine ⟨?_, ?_, fun _ h0 ↦ absurd h0 (lt_irrefl 0)⟩
      · rw [hcact_q]; exact isFeasibleDiv_self q hf1 0
      · rw [hcg_eq]; exact (optGamma_mem_Icc hf1 q 0 n).1
    · have hopt_mem := optGamma_mem_Icc hf1 q δ n
      have hopt_lt1 : optGamma q f δ n < 1 := hopt.trans_lt (by norm_num)
      have hq12 : (q n).toReal ≤ 1 / 2 := hopt_mem.1.trans hopt
      have hq1 : (q n).toReal < 1 := hq12.trans_lt (by norm_num)
      have hroot : bernoulliKL (q n).toReal (optGamma q f δ n) = δ :=
        propProfileReal_optGamma_eq hf_cvx hf1 hq0_pos hδ hopt_lt1
      have hopt_gt : (q n).toReal < optGamma q f δ n := by
        by_contra! hle
        have heq : optGamma q f δ n = (q n).toReal := le_antisymm hle hopt_mem.1
        rw [heq, bernoulliKL_self hq0_pos hq1] at hroot
        linarith
      have htaylor_gt : δ < bernoulliKLTaylor2 (q n).toReal (optGamma q f δ n) := by
        have h := bernoulliKL_lt_taylor2 hq0_pos ⟨hopt_mem.1, hopt⟩ hopt_gt
        rwa [hroot] at h
      have hhat_lt_opt : cactusGammaRaw (q n).toReal δ < optGamma q f δ n := by
        by_contra! hle
        have hmono : bernoulliKLTaylor2 (q n).toReal (optGamma q f δ n) ≤
            bernoulliKLTaylor2 (q n).toReal (cactusGammaRaw (q n).toReal δ) := by
          rw [bernoulliKLTaylor2_def, bernoulliKLTaylor2_def]
          have hd : 0 < 2 * (q n).toReal * (1 - (q n).toReal) :=
            mul_pos (mul_pos two_pos hq0_pos) (sub_pos.mpr hq1)
          refine div_le_div_of_nonneg_right ?_ hd.le
          exact pow_le_pow_left₀ (sub_nonneg.mpr hopt_mem.1) (by linarith) 2
        rw [bernoulliKLTaylor2_cactusGammaRaw hq0_pos hq1 hδ] at hmono
        linarith
      obtain ⟨h1, h2, h3⟩ := cactus_conservative_of_approx_le_half q n hδ hq0_pos
        (hhat_lt_opt.le.trans hopt)
      exact ⟨h1, h2, fun _ ↦ h3⟩

end CactusConservativeness

/-! ### Concrete `Fin 3` joint intended-domain witness and `Fin 2` mode witness -/

section Witnesses

/-- Weight vector `(1/4, 1/4, 1/2)` on `Fin 3` for the joint intended-domain witness. -/
noncomputable def witnessQWeights : Fin 3 → ℝ :=
  fun i ↦ if i = 0 then 1 / 4 else if i = 1 then 1 / 4 else 1 / 2

/-- `witnessQWeights` is a finite probability distribution on `Fin 3`. -/
theorem isProbDist_witnessQWeights : ProbabilityTheory.IsProbDist witnessQWeights := by
  refine ProbabilityTheory.isProbDist_iff.mpr ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i <;> norm_num [witnessQWeights]
  · rw [Fin.sum_univ_three]; norm_num [witnessQWeights]

/-- Reference distribution `(1/4, 1/4, 1/2)` on `Fin 3` for the joint intended-domain witness. -/
noncomputable def witnessQ : PMF (Fin 3) := isProbDist_witnessQWeights.toPMF

/-- Weight vector `(1/2, 1/4, 1/4)` on `Fin 3` for the joint intended-domain witness. -/
noncomputable def witnessPWeights : Fin 3 → ℝ :=
  fun i ↦ if i = 0 then 1 / 2 else if i = 1 then 1 / 4 else 1 / 4

/-- `witnessPWeights` is a finite probability distribution on `Fin 3`. -/
theorem isProbDist_witnessPWeights : ProbabilityTheory.IsProbDist witnessPWeights := by
  refine ProbabilityTheory.isProbDist_iff.mpr ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i <;> norm_num [witnessPWeights]
  · rw [Fin.sum_univ_three]; norm_num [witnessPWeights]

/-- Draft distribution `(1/2, 1/4, 1/4)` on `Fin 3` for the joint intended-domain witness. -/
noncomputable def witnessP : PMF (Fin 3) := isProbDist_witnessPWeights.toPMF

@[simp] private lemma witnessQ_toReal_zero : (witnessQ 0).toReal = 1 / 4 := by
  rw [witnessQ, ProbabilityTheory.IsProbDist.toReal_toPMF_apply]; norm_num [witnessQWeights]

@[simp] private lemma witnessQ_toReal_one : (witnessQ 1).toReal = 1 / 4 := by
  rw [witnessQ, ProbabilityTheory.IsProbDist.toReal_toPMF_apply]; norm_num [witnessQWeights]

@[simp] private lemma witnessQ_toReal_two : (witnessQ 2).toReal = 1 / 2 := by
  rw [witnessQ, ProbabilityTheory.IsProbDist.toReal_toPMF_apply]; norm_num [witnessQWeights]

private lemma log_one_fourth : Real.log (1 / 4 : ℝ) = -(2 * Real.log 2) := by
  rw [show (1 / 4 : ℝ) = (2 ^ 2 : ℝ)⁻¹ by norm_num, Real.log_inv, Real.log_pow]; norm_num

private lemma log_one_half : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
  rw [one_div, Real.log_inv]

private lemma witnessQ_entropy_eq :
    InformationTheory.pmfShannonEntropyReal witnessQ = 3 / 2 * Real.log 2 := by
  rw [InformationTheory.pmfShannonEntropyReal_def, Fin.sum_univ_three, Real.negMulLog,
    Real.negMulLog, Real.negMulLog, witnessQ_toReal_zero, witnessQ_toReal_one,
    witnessQ_toReal_two, log_one_fourth, log_one_half]
  ring

/-- **Joint intended-domain witness on `Fin 3`**: for `q = (1/4, 1/4, 1/2)`, `p = (1/2, 1/4, 1/4)`,
token `n = 0`, and `δ = 1/16`, simultaneously verifies Cactus conservativeness, strict suboptimality
vs. `optGamma`, exact recovery under `specOneStep`, TAS rejection at `n = 0`, and TAS full
acceptance at `n = 2`. -/
theorem tas_and_cactus_fin_three_witness :
    let δ : ℝ := 1 / 16
    let f : ℝ → ℝ := fun t ↦ t * Real.log t
    0 < (witnessQ 0).toReal ∧ (witnessQ 0).toReal < 1 / 2 ∧
      cactusGammaRaw (witnessQ 0).toReal δ ≤ 1 / 2 ∧
      optGamma witnessQ f δ 0 ≤ 1 / 2 ∧
      IsFeasibleDiv witnessQ f δ (cactusDist witnessQ δ 0) ∧
      cactusGamma witnessQ δ 0 < optGamma witnessQ f δ 0 ∧
      specOneStep witnessP (specAcceptRate witnessP (cactusDist witnessQ δ 0))
        (specAcceptRate_nonneg _ _) (specAcceptRate_le_one _ _)
        (specRecoverDist witnessP (cactusDist witnessQ δ 0)) = cactusDist witnessQ δ 0 ∧
      (¬ Real.exp (-InformationTheory.pmfShannonEntropyReal witnessQ - δ) ≤ (witnessQ 0).toReal ∧
        tasOptGamma witnessQ δ 0 < 1) ∧
      (Real.exp (-InformationTheory.pmfShannonEntropyReal witnessQ - δ) ≤ (witnessQ 2).toReal ∧
        tasOptGamma witnessQ δ 2 = 1) := by
  let δ : ℝ := 1 / 16
  let f : ℝ → ℝ := fun t ↦ t * Real.log t
  have hcvx : ConvexOn ℝ (Set.Ioi (0 : ℝ)) f :=
    convexOn_mul_log.subset (Ioi_subset_Ici le_rfl) (convex_Ioi (0 : ℝ))
  have hf1 : f 1 = 0 := by simp [f]
  have hscvx : StrictConvexOn ℝ (Set.Ioi (0 : ℝ)) f :=
    strictConvexOn_mul_log.subset (Ioi_subset_Ici le_rfl) (convex_Ioi (0 : ℝ))
  have hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := by
    simpa [f] using (Real.continuous_mul_log.continuousAt (x := 0)).tendsto.mono_left
      nhdsWithin_le_nhds
  have hq0_pos : 0 < (witnessQ 0).toReal := by rw [witnessQ_toReal_zero]; norm_num
  have hq0_lt : (witnessQ 0).toReal < 1 / 2 := by rw [witnessQ_toReal_zero]; norm_num
  have hhat : cactusGammaRaw (witnessQ 0).toReal δ ≤ 1 / 2 := by
    rw [cactusGammaRaw_le_half_iff hq0_pos hq0_lt.le (by norm_num : (0 : ℝ) ≤ δ),
      witnessQ_toReal_zero]
    norm_num [δ]
  have hlog34 : 1 / 4 ≤ Real.log (4 / 3 : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 4)
    rw [show (4 / 3 : ℝ) = (3 / 4 : ℝ)⁻¹ by norm_num, Real.log_inv]; linarith
  have hkl_half : 1 / 8 ≤ bernoulliKL (1 / 4) (1 / 2) := by
    rw [bernoulliKL_eq (by norm_num) (by norm_num) (1 / 2),
      show (1 / 2 : ℝ) / (1 / 4) = 2 by norm_num,
      show (1 - (1 / 2 : ℝ)) / (1 - 1 / 4) = 2 / 3 by norm_num,
      show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num, ← mul_add,
      ← Real.log_mul two_ne_zero (by norm_num)]
    norm_num; linarith
  have hopt_le_half : optGamma witnessQ f δ 0 ≤ 1 / 2 := by
    by_contra! hgt
    have hopt_mem := optGamma_mem_Icc hf1 witnessQ δ 0
    have hq0_lt1 : (witnessQ 0).toReal < 1 := hq0_lt.trans (by norm_num)
    have hmono := strictMonoOn_propProfileReal_Icc hscvx hcont0 hq0_pos hq0_lt1
      ⟨by rw [witnessQ_toReal_zero]; norm_num, by norm_num⟩ hopt_mem hgt
    have hprof_opt : propProfileReal (witnessQ 0).toReal f (optGamma witnessQ f δ 0) ≤ δ := by
      have hfeas := pmfFDiv_propDist_optGamma_le hcvx hf1 witnessQ δ 0
      rw [pmfFDiv_propDist_eq_ofReal_of_tendsto hcvx hf1 hcont0 hq0_pos hq0_lt1
        ⟨ENNReal.toReal_nonneg.trans hopt_mem.1, hopt_mem.2⟩] at hfeas
      exact (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ δ)).mp hfeas
    rw [witnessQ_toReal_zero] at hmono hprof_opt
    change bernoulliKL (1 / 4) (1 / 2) < propProfileReal (1 / 4) f (optGamma witnessQ f δ 0)
      at hmono
    linarith
  obtain ⟨hfeas, _, hstrict⟩ := cactus_conservative witnessQ 0 (by norm_num : (0 : ℝ) ≤ δ)
    hopt_le_half
  obtain ⟨_, hlt_opt⟩ := hstrict hq0_pos (by norm_num : (0 : ℝ) < δ)
  have hlog2_ge : 1 / 2 ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
    rw [log_one_half] at h; linarith
  have htas0_not : ¬ Real.exp (-InformationTheory.pmfShannonEntropyReal witnessQ - δ) ≤
      (witnessQ 0).toReal := by
    rw [witnessQ_entropy_eq, witnessQ_toReal_zero, ← Real.le_log_iff_exp_le (by norm_num),
      log_one_fourth]
    linarith
  have htas0_lt : tasOptGamma witnessQ δ 0 < 1 :=
    lt_of_le_of_ne (tasOptGamma_mem_Icc witnessQ δ 0).2
      (mt (tasOptGamma_eq_one_iff witnessQ (by norm_num : (0 : ℝ) ≤ δ) 0).mp htas0_not)
  have htas2_le : Real.exp (-InformationTheory.pmfShannonEntropyReal witnessQ - δ) ≤
      (witnessQ 2).toReal := by
    rw [witnessQ_entropy_eq, witnessQ_toReal_two, ← Real.le_log_iff_exp_le (by norm_num),
      log_one_half]
    linarith
  exact ⟨hq0_pos, hq0_lt, hhat, hopt_le_half, hfeas, hlt_opt,
    specOneStep_eq_target witnessP (cactusDist witnessQ δ 0), ⟨htas0_not, htas0_lt⟩,
    ⟨htas2_le, (tasOptGamma_eq_one_iff witnessQ (by norm_num : (0 : ℝ) ≤ δ) 2).mpr htas2_le⟩⟩

/-- **Mode counterexample to the unrestricted ratio formula**: for `q = (3/4, 1/4)` on `Fin 2`,
`n = 0` (the mode), `m = 1`, and `δ = 0`, we have `tasOptGamma q 0 0 = 1`, whereas the ratio
formula with `(q 1).toReal < (q 0).toReal` evaluates to `3 / 4 < 1`. -/
theorem tas_ratio_mode_counterexample :
    let q : PMF (Fin 2) :=
      (ProbabilityTheory.isProbDist_binaryPrior (p := (3 / 4 : ℝ))
        (by norm_num) (by norm_num)).toPMF
    tasOptGamma q 0 0 = 1 ∧
      min ((InformationTheory.pmfShannonEntropyReal q + 0 + Real.log (q 1).toReal) /
        Real.log ((q 1).toReal / (q 0).toReal)) 1 = 3 / 4 := by
  let q : PMF (Fin 2) :=
    (ProbabilityTheory.isProbDist_binaryPrior (p := (3 / 4 : ℝ)) (by norm_num) (by norm_num)).toPMF
  have hq0 : (q 0).toReal = 3 / 4 := by
    rw [ProbabilityTheory.IsProbDist.toReal_toPMF_apply, ProbabilityTheory.binaryPrior_zero]
  have hq1 : (q 1).toReal = 1 / 4 := by
    rw [ProbabilityTheory.IsProbDist.toReal_toPMF_apply, ProbabilityTheory.binaryPrior_one]
    norm_num
  have hH : InformationTheory.pmfShannonEntropyReal q = -(3 / 4 : ℝ) * Real.log 3 + Real.log 4 := by
    rw [InformationTheory.pmfShannonEntropyReal_def, Fin.sum_univ_two, Real.negMulLog,
      Real.negMulLog, hq0, hq1, Real.log_div (by norm_num) (by norm_num),
      show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num, Real.log_inv]
    ring
  have hlog3 : Real.log 3 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 3)).ne'
  have hratio :
      (InformationTheory.pmfShannonEntropyReal q + 0 + Real.log (q 1).toReal) /
        Real.log ((q 1).toReal / (q 0).toReal) = 3 / 4 := by
    rw [hH, hq0, hq1, show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num, Real.log_inv,
      show (4 : ℝ)⁻¹ / (3 / 4) = (3 : ℝ)⁻¹ by norm_num, Real.log_inv]
    field_simp [hlog3]; ring
  have hopt1 : tasOptGamma q 0 0 = 1 := by
    rw [tasOptGamma_eq_one_iff q le_rfl 0, hH, hq0, ← Real.le_log_iff_exp_le (by norm_num),
      Real.log_div (by norm_num) (by norm_num)]
    linarith [Real.log_pos (by norm_num : (1 : ℝ) < 3)]
  exact ⟨hopt1, by rw [hratio]; norm_num⟩

/-- **Sign counterexample for the off-token difference sum**: for `q = (1/4, 1/4, 1/2)` on
`Fin 3`, `n = 0`, `m = 2 = \mathrm{argmax}_i q(i)`, `γ = 0`, and `h = PMF.pure 1`, the off-`0` sum
`∑_{i ≠ 0} (q(i) - h(i))(-log q(i)) = -log 2` is strictly less than the two-point sum `0`,
showing the two-point allocation maximizes (rather than minimizes) this sum. -/
theorem tas_two_point_min_counterexample :
    let q : PMF (Fin 3) := witnessQ
    let h : PMF (Fin 3) := PMF.pure 1
    let htwo : PMF (Fin 3) := tasTwoPointDist 0 2 (by decide) 0 le_rfl zero_le_one
    (∀ i : Fin 3, (q i).toReal ≤ (q 2).toReal) ∧ q 2 ≠ 0 ∧ (h 0).toReal = 0 ∧
      h.support ⊆ q.support ∧
      ∑ i ∈ Finset.univ.erase (0 : Fin 3),
          ((q i).toReal - (h i).toReal) * (-Real.log (q i).toReal) <
        ∑ i ∈ Finset.univ.erase (0 : Fin 3),
          ((q i).toReal - (htwo i).toReal) * (-Real.log (q i).toReal) := by
  let q : PMF (Fin 3) := witnessQ
  let h : PMF (Fin 3) := PMF.pure 1
  let htwo : PMF (Fin 3) := tasTwoPointDist 0 2 (by decide) 0 le_rfl zero_le_one
  have hmax : ∀ i : Fin 3, (q i).toReal ≤ (q 2).toReal := fun i ↦ by fin_cases i <;> norm_num [q]
  have hq2 : q 2 ≠ 0 := fun h0 ↦ by
    have h12 : (q 2).toReal = 1 / 2 := witnessQ_toReal_two
    rw [h0, ENNReal.toReal_zero] at h12; norm_num at h12
  have hsub : h.support ⊆ q.support := fun i hi ↦ by
    rw [PMF.mem_support_iff] at hi ⊢
    have hi1 : i = 1 := by simpa [h] using hi
    subst hi1; intro h0
    have h14 : (q 1).toReal = 1 / 4 := witnessQ_toReal_one
    rw [h0, ENNReal.toReal_zero] at h14; norm_num at h14
  have herase : Finset.univ.erase (0 : Fin 3) = {1, 2} := by decide
  have htwo1 : (htwo 1).toReal = 0 :=
    tasTwoPointDist_toReal_of_ne 0 2 (by decide) 0 le_rfl zero_le_one (by decide) (by decide)
  have htwo2 : (htwo 2).toReal = 1 :=
    (tasTwoPointDist_toReal_right 0 2 (by decide) 0 le_rfl zero_le_one).trans (by norm_num)
  have hlhs : ∑ i ∈ Finset.univ.erase (0 : Fin 3),
      ((q i).toReal - (h i).toReal) * (-Real.log (q i).toReal) = -Real.log 2 := by
    rw [herase, Finset.sum_pair (by decide), show q = witnessQ from rfl, witnessQ_toReal_one,
      witnessQ_toReal_two, show (h 1).toReal = 1 by simp [h], show (h 2).toReal = 0 by simp [h],
      log_one_fourth, log_one_half]
    ring
  have hrhs : ∑ i ∈ Finset.univ.erase (0 : Fin 3),
      ((q i).toReal - (htwo i).toReal) * (-Real.log (q i).toReal) = 0 := by
    rw [herase, Finset.sum_pair (by decide), show q = witnessQ from rfl, witnessQ_toReal_one,
      witnessQ_toReal_two, htwo1, htwo2, log_one_fourth, log_one_half]
    ring
  refine ⟨hmax, hq2, by simp, hsub, ?_⟩
  rw [hlhs, hrhs]; linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]

end Witnesses

end Papers.arxiv_2604_04987
