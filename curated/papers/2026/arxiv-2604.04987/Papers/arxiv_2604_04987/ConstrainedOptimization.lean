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

import Mathlib.Analysis.Convex.Slope
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Constrained Optimization Formulation and General Solution

Formalizes Section 2.2 (through Theorem 2) and Appendix `apx:prf:general-solution` of Yongchang
Hao and Lili Mou, *Cactus: Accelerating Auto-Regressive Decoding with Constrained Acceptance
Speculative Sampling* (`arXiv:2604.04987v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2604_04987.acceptObjective`, `Papers.arxiv_2604_04987.IsFeasibleDiv`:
  acceptance probability objective and $f$-divergence feasibility predicate.
* `Papers.arxiv_2604_04987.propDistWeights`,
  `Papers.arxiv_2604_04987.isProbDist_propDistWeights`, `Papers.arxiv_2604_04987.propDist`:
  proportional distribution family allocating $\gamma$ to $n$ and scaling off-$n$ masses by $q$.
* `Papers.arxiv_2604_04987.minimalDiv_subset_opt`,
  `Papers.arxiv_2604_04987.minimalDiv_subset_unique`,
  `Papers.arxiv_2604_04987.pmfFDiv_propDist_le`: proportional subset divergence minimization
  and universal `PMF` $f$-divergence optimality of `propDist`.
* `Papers.arxiv_2604_04987.propProfileReal`,
  `Papers.arxiv_2604_04987.pmfFDiv_propDist_eq_ofReal`,
  `Papers.arxiv_2604_04987.monotoneOn_pmfFDiv_propDist`, `Papers.arxiv_2604_04987.optGamma`,
  `Papers.arxiv_2604_04987.optGamma_eq_root_of_lt_one`,
  `Papers.arxiv_2604_04987.optGamma_unique_root`,
  `Papers.arxiv_2604_04987.general_solution_isOptimal`: divergence profile, monotonicity,
  optimal threshold `optGamma`, root uniqueness, and constrained optimality.
* `Papers.arxiv_2604_04987.theorem2_kl_no_root_counterexample`,
  `Papers.arxiv_2604_04987.theorem2_flat_convex_suboptimal_root`,
  `Papers.arxiv_2604_04987.lemma1_flat_convex_nonunique_counterexample`: $\mathrm{Fin}\,2$
  witnesses for unclamped roots, non-optimal roots, and non-unique subset minimizers.

## Source correspondence

Corresponds to `content.tex` (`arXiv:2604.04987v1`):
Objective `(2)` (`\label{def:instance-prob}`: `acceptObjective`, `IsFeasibleDiv`), proportional
ansatz (`\label{eq:hsol}`: `propDistWeights`, `propDist`), Lemma 1 (`\label{lem:minimal-div}`:
`minimalDiv_subset_opt`, `minimalDiv_subset_unique`, `pmfFDiv_propDist_le`), and Theorem 2
(`\label{thm:general-solution}`, Appendix `\label{apx:prf:general-solution}`: `propProfileReal`,
`optGamma`, `optGamma_eq_root_of_lt_one`, `optGamma_unique_root`, `general_solution_isOptimal`).

## Formalization Notes

In `arXiv:2604.04987v1` (Theorem 2 `\label{thm:general-solution}` and Appendix
`\label{apx:prf:general-solution}`): (1) when $\delta > D_f(\delta_n \Vert q)$,
$\Phi(\gamma) = \delta$ has no root in $[q(n), 1]$ and $\gamma > 1$ puts
$(1 - \gamma)/(1 - q(n)) < 0$ outside $[0, \infty)$ (`theorem2_kl_no_root_counterexample`);
(2) without strict convexity of $f$ on $(0, \infty)$, the uniqueness claim in Lemma 1 fails
(`lemma1_flat_convex_nonunique_counterexample`) and smaller roots of $\Phi(\gamma) = \delta$ in
$[q(n), 1]$ can be strictly suboptimal (`theorem2_flat_convex_suboptimal_root`).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2604_04987

/-! ### Acceptance probability objective and divergence feasibility -/

section ObjectiveAndFeasibility

/-- Single-step acceptance probability objective $\min\{h(n)/p(n), 1\}$ at a drafted token $n$,
returning $1$ when $p(n) = 0$. -/
noncomputable def acceptObjective {V : Type*} (p h : PMF V) (n : V) : ℝ :=
  if p n = 0 then 1 else min ((h n).toReal / (p n).toReal) 1

/-- Definitional unfolding of `acceptObjective`. -/
theorem acceptObjective_def {V : Type*} (p h : PMF V) (n : V) :
    acceptObjective p h n = if p n = 0 then 1 else min ((h n).toReal / (p n).toReal) 1 := rfl

/-- Evaluation of `acceptObjective` when the draft probability at $n$ vanishes. -/
@[simp, grind =]
theorem acceptObjective_of_eq_zero {V : Type*} {p : PMF V} (h : PMF V) {n : V}
    (hp : p n = 0) : acceptObjective p h n = 1 := by rw [acceptObjective_def, ite_eq_left hp]

/-- Evaluation of `acceptObjective` when the draft probability at $n$ is nonzero. -/
theorem acceptObjective_of_ne_zero {V : Type*} {p : PMF V} (h : PMF V) {n : V}
    (hp : p n ≠ 0) : acceptObjective p h n = min ((h n).toReal / (p n).toReal) 1 := by
  rw [acceptObjective_def, ite_eq_right hp]

/-- Nonnegativity of `acceptObjective`. -/
theorem acceptObjective_nonneg {V : Type*} (p h : PMF V) (n : V) : 0 ≤ acceptObjective p h n := by
  rw [acceptObjective_def]; split_ifs <;>
    [exact zero_le_one; exact le_min (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      zero_le_one]

/-- Upper bound `acceptObjective p h n ≤ 1`. -/
theorem acceptObjective_le_one {V : Type*} (p h : PMF V) (n : V) : acceptObjective p h n ≤ 1 := by
  rw [acceptObjective_def]; split_ifs <;> [exact le_rfl; exact min_le_right _ _]

/-- Monotonicity of `acceptObjective p · n` in `(h n).toReal`. -/
theorem acceptObjective_mono {V : Type*} (p : PMF V) {h₁ h₂ : PMF V} {n : V}
    (hle : (h₁ n).toReal ≤ (h₂ n).toReal) : acceptObjective p h₁ n ≤ acceptObjective p h₂ n := by
  rw [acceptObjective_def, acceptObjective_def]; split_ifs <;>
    [exact le_rfl; exact min_le_min_right 1 (div_le_div_of_nonneg_right hle ENNReal.toReal_nonneg)]

/-- Feasibility predicate asserting `InformationTheory.pmfFDiv f h q ≤ ENNReal.ofReal δ`. -/
def IsFeasibleDiv {V : Type*} (q : PMF V) (f : ℝ → ℝ) (δ : ℝ) (h : PMF V) : Prop :=
  InformationTheory.pmfFDiv f h q ≤ ENNReal.ofReal δ

/-- Definitional unfolding of `IsFeasibleDiv`. -/
theorem isFeasibleDiv_def {V : Type*} (q : PMF V) (f : ℝ → ℝ) (δ : ℝ) (h : PMF V) :
    IsFeasibleDiv q f δ h = (InformationTheory.pmfFDiv f h q ≤ ENNReal.ofReal δ) := rfl

/-- Characterization of `IsFeasibleDiv`. -/
@[simp, grind =]
theorem isFeasibleDiv_iff {V : Type*} (q : PMF V) (f : ℝ → ℝ) (δ : ℝ) (h : PMF V) :
    IsFeasibleDiv q f δ h ↔ InformationTheory.pmfFDiv f h q ≤ ENNReal.ofReal δ := Iff.rfl

/-- The reference distribution `q` itself is always $f$-divergence feasible when `f 1 = 0`. -/
theorem isFeasibleDiv_self {V : Type*} (q : PMF V) {f : ℝ → ℝ} (hf1 : f 1 = 0) (δ : ℝ) :
    IsFeasibleDiv q f δ q := by
  rw [isFeasibleDiv_iff, InformationTheory.pmfFDiv_self hf1 q]; exact zero_le

end ObjectiveAndFeasibility

/-! ### Proportional distribution family -/

section ProportionalFamily

private lemma sum_erase_toReal_eq_one_sub {V : Type*} [Fintype V] [DecidableEq V]
    (q : PMF V) (n : V) : ∑ i ∈ Finset.univ.erase n, (q i).toReal = 1 - (q n).toReal := by
  have htot := q.sum_toReal_eq_one
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ n)] at htot; linarith

/-- Real weight vector assigning mass `γ` to `n` and scaling `q i` proportionally on `i ≠ n`. -/
noncomputable def propDistWeights {V : Type*} [DecidableEq V]
    (q : PMF V) (n : V) (γ : ℝ) (i : V) : ℝ :=
  if i = n then γ else ((1 - γ) / (1 - (q n).toReal)) * (q i).toReal

/-- Definitional unfolding of `propDistWeights`. -/
theorem propDistWeights_def {V : Type*} [DecidableEq V] (q : PMF V) (n : V) (γ : ℝ) (i : V) :
    propDistWeights q n γ i =
      if i = n then γ else ((1 - γ) / (1 - (q n).toReal)) * (q i).toReal := rfl

/-- Evaluation of `propDistWeights` at the distinguished token `n`. -/
@[simp, grind =]
theorem propDistWeights_self {V : Type*} [DecidableEq V] (q : PMF V) (n : V) (γ : ℝ) :
    propDistWeights q n γ n = γ := by simp [propDistWeights_def]

/-- Evaluation of `propDistWeights` away from the distinguished token `n`. -/
@[simp, grind =]
theorem propDistWeights_ne {V : Type*} [DecidableEq V] (q : PMF V) {n i : V} (γ : ℝ)
    (hi : i ≠ n) : propDistWeights q n γ i = ((1 - γ) / (1 - (q n).toReal)) * (q i).toReal := by
  rw [propDistWeights_def, ite_eq_right hi]

/-- When `0 ≤ γ ≤ 1` and `(q n).toReal < 1`, `propDistWeights q n γ` is a finite probability
distribution. -/
theorem isProbDist_propDistWeights {V : Type*} [Fintype V] [DecidableEq V]
    {q : PMF V} {n : V} {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hqn : (q n).toReal < 1) :
    ProbabilityTheory.IsProbDist (propDistWeights q n γ) := by
  refine ProbabilityTheory.isProbDist_iff.mpr ⟨fun i ↦ ?_, ?_⟩
  · by_cases hi : i = n
    · subst hi; simpa using hγ0
    · rw [propDistWeights_ne q γ hi]
      exact mul_nonneg (div_nonneg (sub_nonneg.mpr hγ1) (sub_pos.mpr hqn).le) ENNReal.toReal_nonneg
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ n), propDistWeights_self,
      Finset.sum_congr rfl fun i hi ↦ propDistWeights_ne q γ (Finset.ne_of_mem_erase hi),
      ← Finset.mul_sum, sum_erase_toReal_eq_one_sub q n,
      div_mul_cancel₀ _ (sub_ne_zero.mpr hqn.ne')]
    ring

private lemma pmf_eq_pure_of_toReal_eq_one {V : Type*} [Finite V]
    {q : PMF V} {n : V} (hqn : (q n).toReal = 1) : q = PMF.pure n := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hzero : ∀ i ∈ Finset.univ.erase n, (q i).toReal = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ ENNReal.toReal_nonneg).mp
      (by rw [sum_erase_toReal_eq_one_sub q n, hqn, sub_self])
  ext i; by_cases hi : i = n
  · subst hi; rw [PMF.pure_apply, ite_eq_left rfl, ← ENNReal.ofReal_toReal (q.apply_ne_top i),
      hqn, ENNReal.ofReal_one]
  · rw [PMF.pure_apply, ite_eq_right hi, ← ENNReal.ofReal_toReal (q.apply_ne_top i),
      hzero i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩), ENNReal.ofReal_zero]

/-- Proportional probability mass function with weight `γ` at `n` and remaining mass scaled
proportionally to `q` off `n` when `0 ≤ γ ≤ 1` and `(q n).toReal < 1`, falling back to
`PMF.pure n` when `γ = 1` and `(q n).toReal = 1`, and to `q` otherwise. -/
noncomputable def propDist {V : Type*} [Fintype V] [DecidableEq V]
    (q : PMF V) (n : V) (γ : ℝ) : PMF V := by
  classical
  exact if h : 0 ≤ γ ∧ γ ≤ 1 ∧ (q n).toReal < 1 then
    (isProbDist_propDistWeights h.1 h.2.1 h.2.2).toPMF
  else if γ = 1 ∧ (q n).toReal = 1 then PMF.pure n else q

/-- Definitional unfolding of `propDist`. -/
theorem propDist_def {V : Type*} [Fintype V] [DecidableEq V] (q : PMF V) (n : V) (γ : ℝ) :
    propDist q n γ = by
      classical
      exact if h : 0 ≤ γ ∧ γ ≤ 1 ∧ (q n).toReal < 1 then
        (isProbDist_propDistWeights h.1 h.2.1 h.2.2).toPMF
      else if γ = 1 ∧ (q n).toReal = 1 then PMF.pure n else q := rfl

/-- Inside `0 ≤ γ ≤ 1` and `(q n).toReal < 1`, `propDist q n γ` is
`(isProbDist_propDistWeights ...).toPMF`. -/
theorem propDist_eq_toPMF {V : Type*} [Fintype V] [DecidableEq V]
    {q : PMF V} {n : V} {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hqn : (q n).toReal < 1) :
    propDist q n γ = (isProbDist_propDistWeights hγ0 hγ1 hqn).toPMF := by
  classical
  rw [propDist_def]; split_ifs with h <;> first | rfl | exact absurd ⟨hγ0, hγ1, hqn⟩ h

/-- Evaluation of `propDist q n γ` at the distinguished token `n`. -/
theorem propDist_apply_self {V : Type*} [Fintype V] [DecidableEq V]
    {q : PMF V} {n : V} {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hqn : (q n).toReal < 1) :
    propDist q n γ n = ENNReal.ofReal γ := by
  rw [propDist_eq_toPMF hγ0 hγ1 hqn, ProbabilityTheory.IsProbDist.toPMF_apply, propDistWeights_self]

/-- Evaluation of `propDist q n γ` at tokens `i ≠ n`. -/
theorem propDist_apply_ne {V : Type*} [Fintype V] [DecidableEq V]
    {q : PMF V} {n i : V} {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hqn : (q n).toReal < 1)
    (hi : i ≠ n) :
    propDist q n γ i = ENNReal.ofReal (((1 - γ) / (1 - (q n).toReal)) * (q i).toReal) := by
  rw [propDist_eq_toPMF hγ0 hγ1 hqn, ProbabilityTheory.IsProbDist.toPMF_apply,
    propDistWeights_ne q γ hi]

/-- Real probability of `propDist q n γ` at the distinguished token `n`. -/
theorem propDist_toReal_self {V : Type*} [Fintype V] [DecidableEq V]
    {q : PMF V} {n : V} {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hqn : (q n).toReal < 1) :
    (propDist q n γ n).toReal = γ := by
  rw [propDist_apply_self hγ0 hγ1 hqn, ENNReal.toReal_ofReal hγ0]

/-- Real probability of `propDist q n γ` at tokens `i ≠ n`. -/
theorem propDist_toReal_ne {V : Type*} [Fintype V] [DecidableEq V]
    {q : PMF V} {n i : V} {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hqn : (q n).toReal < 1)
    (hi : i ≠ n) : (propDist q n γ i).toReal = ((1 - γ) / (1 - (q n).toReal)) * (q i).toReal := by
  rw [propDist_apply_ne hγ0 hγ1 hqn hi, ENNReal.toReal_ofReal
    (mul_nonneg (div_nonneg (sub_nonneg.mpr hγ1) (sub_pos.mpr hqn).le) ENNReal.toReal_nonneg)]

/-- At `γ = 1`, `propDist q n 1` equals the point mass `PMF.pure n`. -/
@[simp, grind =]
theorem propDist_one {V : Type*} [Fintype V] [DecidableEq V] (q : PMF V) (n : V) :
    propDist q n 1 = PMF.pure n := by
  rcases lt_or_ge (q n).toReal 1 with hqn | hqn
  · ext i; by_cases hi : i = n
    · subst hi; rw [propDist_apply_self zero_le_one le_rfl hqn, ENNReal.ofReal_one, PMF.pure_apply]
      simp
    · rw [propDist_apply_ne zero_le_one le_rfl hqn hi, sub_self, zero_div, zero_mul,
        ENNReal.ofReal_zero, PMF.pure_apply]; simp [hi]
  · have hq1 : (q n).toReal = 1 := le_antisymm (q.isProbDist_toProbDist.le_one n) hqn
    classical
    rw [propDist_def]; split_ifs with h1 h2
    · exact absurd hq1 h1.2.2.ne
    · rfl
    · exact absurd ⟨rfl, hq1⟩ h2

/-- At `γ = (q n).toReal`, `propDist q n (q n).toReal` recovers `q`. -/
@[simp, grind =]
theorem propDist_self_prob {V : Type*} [Fintype V] [DecidableEq V] (q : PMF V) (n : V) :
    propDist q n (q n).toReal = q := by
  rcases lt_or_ge (q n).toReal 1 with hqn | hqn
  · ext i; by_cases hi : i = n
    · subst hi; rw [propDist_apply_self ENNReal.toReal_nonneg hqn.le hqn,
        ENNReal.ofReal_toReal (q.apply_ne_top i)]
    · rw [propDist_apply_ne ENNReal.toReal_nonneg hqn.le hqn hi,
        div_self (sub_ne_zero.mpr hqn.ne'), one_mul, ENNReal.ofReal_toReal (q.apply_ne_top i)]
  · have hq1 : (q n).toReal = 1 := le_antisymm (q.isProbDist_toProbDist.le_one n) hqn
    rw [hq1, propDist_one, (pmf_eq_pure_of_toReal_eq_one hq1).symm]

/-- Support containment `(propDist q n γ).support ⊆ q.support` whenever `0 < (q n).toReal` or
`γ = (q n).toReal`. -/
theorem propDist_support_subset {V : Type*} [Fintype V] [DecidableEq V]
    {q : PMF V} {n : V} {γ : ℝ} (h : 0 < (q n).toReal ∨ γ = (q n).toReal) :
    (propDist q n γ).support ⊆ q.support := by
  rcases h with hq0 | rfl; swap; · rw [propDist_self_prob]
  classical
  rw [propDist_def]; split_ifs with hbox hpure
  · intro i hi; rw [PMF.mem_support_iff, ProbabilityTheory.IsProbDist.toPMF_apply] at hi
    have hpos : 0 < propDistWeights q n γ i :=
      by_contra fun hle ↦ hi (ENNReal.ofReal_of_nonpos (not_lt.mp hle))
    rw [PMF.mem_support_iff]; intro hqi; by_cases hin : i = n
    · subst hin; rw [hqi, ENNReal.toReal_zero] at hq0; exact lt_irrefl 0 hq0
    · rw [propDistWeights_ne q γ hin, hqi, ENNReal.toReal_zero, mul_zero] at hpos
      exact lt_irrefl 0 hpos
  · intro i hi; rw [PMF.mem_support_iff, PMF.pure_apply] at hi
    have hin : i = n := by_contra fun hne ↦ by simp [hne] at hi
    subst hin; rw [PMF.mem_support_iff]; intro hqn
    rw [hqn, ENNReal.toReal_zero] at hq0; exact lt_irrefl 0 hq0
  · exact Subset.rfl

end ProportionalFamily

/-! ### Proportional subset minimization and `pmfFDiv` optimality -/

section MinimalDivergence

/-- **Proportional subset minimization**: for `f` convex on `[0, ∞)` and nonnegative weights `q`
on `S : Finset V` with `0 < ∑ i ∈ S, q i` and `0 ≤ α`, `h*(i) = (α / ∑ j ∈ S, q j) * q i` is
feasible and minimizes `∑ i ∈ S, q i * f (h i / q i)` among nonnegative `h` supported on
`{i ∈ S | q i ≠ 0}` summing to `α` on `S`. -/
theorem minimalDiv_subset_opt {V : Type*} {f : ℝ → ℝ} (hcvx : ConvexOn ℝ (Set.Ici 0) f)
    (S : Finset V) {q : V → ℝ} (hq : ∀ i ∈ S, 0 ≤ q i) (hQ : 0 < ∑ i ∈ S, q i)
    {α : ℝ} (hα : 0 ≤ α) :
    let hStar : V → ℝ := fun i ↦ (α / ∑ j ∈ S, q j) * q i
    (∀ i ∈ S, 0 ≤ hStar i) ∧ (∀ i ∈ S, q i = 0 → hStar i = 0) ∧ (∑ i ∈ S, hStar i = α) ∧
      ∀ h : V → ℝ, (∀ i ∈ S, 0 ≤ h i) → (∀ i ∈ S, q i = 0 → h i = 0) →
        ∑ i ∈ S, h i = α → ∑ i ∈ S, q i * f (hStar i / q i) ≤ ∑ i ∈ S, q i * f (h i / q i) := by
  let hStar : V → ℝ := fun i ↦ (α / ∑ j ∈ S, q j) * q i
  have hstar_val : ∑ i ∈ S, q i * f (hStar i / q i) =
      (∑ i ∈ S, q i) * f (α / ∑ j ∈ S, q j) := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hqi : q i = 0 <;> [simp [hqi]; simp [hStar, mul_div_cancel_right₀ _ hqi]]
  refine ⟨fun i hi ↦ mul_nonneg (div_nonneg hα hQ.le) (hq i hi), fun i _ hqi ↦ by simp [hqi],
    by change ∑ i ∈ S, (α / ∑ j ∈ S, q j) * q i = α
       rw [← Finset.mul_sum, div_mul_cancel₀ _ hQ.ne'], ?_⟩
  intro h hh hsupp hsum; rw [hstar_val, ← hsum]
  exact InformationTheory.sum_mul_f_div_le hcvx S hq hh hsupp hQ

/-- **Uniqueness of the proportional subset minimizer**: under strict convexity of `f` on
`(0, ∞)` together with convexity on `[0, ∞)`, a feasible allocation `h` achieves the minimal
subset divergence sum if and only if `h i = (α / ∑ j ∈ S, q j) * q i` for every `i ∈ S`. -/
theorem minimalDiv_subset_unique {V : Type*} {f : ℝ → ℝ}
    (hcvx : ConvexOn ℝ (Set.Ici 0) f) (hscvx : StrictConvexOn ℝ (Set.Ioi 0) f)
    (S : Finset V) {q : V → ℝ} (hq : ∀ i ∈ S, 0 ≤ q i) (hQ : 0 < ∑ i ∈ S, q i)
    {α : ℝ} {h : V → ℝ} (hh : ∀ i ∈ S, 0 ≤ h i) (hsupp : ∀ i ∈ S, q i = 0 → h i = 0)
    (hsum : ∑ i ∈ S, h i = α) :
    ∑ i ∈ S, q i * f (h i / q i) =
        ∑ i ∈ S, q i * f (((α / ∑ j ∈ S, q j) * q i) / q i) ↔
      ∀ i ∈ S, h i = (α / ∑ j ∈ S, q j) * q i := by
  have hscvx_ici := InformationTheory.strictConvexOn_Ici_of_convexOn_Ici_of_strictConvexOn_Ioi
    hcvx hscvx
  have hstar_val : ∑ i ∈ S, q i * f (((α / ∑ j ∈ S, q j) * q i) / q i) =
      (∑ i ∈ S, q i) * f (α / ∑ j ∈ S, q j) := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hqi : q i = 0 <;> [simp [hqi]; rw [mul_div_cancel_right₀ _ hqi]]
  rw [hstar_val, ← hsum, eq_comm]
  exact (InformationTheory.sum_mul_f_div_eq_iff hscvx_ici S hq hh hsupp hQ).trans (by simp [hsum])

/-- **Universal `PMF` optimality of proportional reallocation**: for any convex generator `f` on
`(0, ∞)` with `f 1 = 0`, `(q n).toReal < 1`, and any distribution `h : PMF V`, replacing `h` by
`propDist q n (h n).toReal` does not increase `InformationTheory.pmfFDiv f · q`. -/
theorem pmfFDiv_propDist_le {V : Type*} [Fintype V] [DecidableEq V] {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    {q : PMF V} {n : V} (hqn : (q n).toReal < 1) (h : PMF V) :
    InformationTheory.pmfFDiv f (propDist q n (h n).toReal) q ≤
      InformationTheory.pmfFDiv f h q := by
  by_cases hsub : h.support ⊆ q.support; swap
  · rw [InformationTheory.pmfFDiv_of_not_support_subset f hsub]; exact le_top
  set γ : ℝ := (h n).toReal
  rcases (ENNReal.toReal_nonneg (a := q n)).eq_or_lt with hq0_eq | hq0_pos
  · have hqn0 : q n = 0 :=
      ((ENNReal.toReal_eq_zero_iff (q n)).mp hq0_eq.symm).resolve_right (q.apply_ne_top n)
    have hn_eq : h n = 0 := by_contra fun hne ↦
      (q.mem_support_iff n).mp (hsub ((h.mem_support_iff n).mpr hne)) hqn0
    have hγ_eq : γ = (q n).toReal := by simp [γ, hn_eq, hqn0]
    rw [hγ_eq, propDist_self_prob, InformationTheory.pmfFDiv_self hf1 q]; exact zero_le
  · have hγ0 : 0 ≤ γ := ENNReal.toReal_nonneg; have hγ1 : γ ≤ 1 := h.isProbDist_toProbDist.le_one n
    set a := InformationTheory.fDivSubgrad f
    have ha : ∀ t > 0, a * (t - 1) ≤ f t := fun t ht ↦ InformationTheory.fDivSubgrad_spec hf hf1 ht
    rw [InformationTheory.pmfFDiv_eq_sum_fDivShifted hf hf1 ha
        (propDist_support_subset (Or.inl hq0_pos)),
      InformationTheory.pmfFDiv_eq_sum_fDivShifted hf hf1 ha hsub,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ n),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ n), propDist_toReal_self hγ0 hγ1 hqn]
    refine add_le_add_right ?_ _
    set S : Finset V := Finset.univ.erase n
    set qR : V → ℝ := fun i ↦ (q i).toReal; set hR : V → ℝ := fun i ↦ (h i).toReal
    have hq_nn : ∀ i ∈ S, 0 ≤ qR i := fun _ _ ↦ ENNReal.toReal_nonneg
    have hsupp_S : ∀ i ∈ S, qR i = 0 → hR i = 0 := fun i _ hqi ↦ by
      have hqi0 := ((ENNReal.toReal_eq_zero_iff (q i)).mp hqi).resolve_right (q.apply_ne_top i)
      simp [hR, by_contra fun hne ↦ (q.mem_support_iff i).mp (hsub ((h.mem_support_iff i).mpr hne))
        hqi0]
    have hq_sum := sum_erase_toReal_eq_one_sub q n; have hh_sum := sum_erase_toReal_eq_one_sub h n
    have hjen := InformationTheory.sum_mul_fDivShifted_le hf hf1 ha S hq_nn
      (fun _ _ ↦ ENNReal.toReal_nonneg) hsupp_S (by rw [hq_sum]; exact sub_pos.mpr hqn)
    rw [ENNReal.ofReal_sum_of_nonneg hq_nn, Finset.sum_mul, hq_sum, hh_sum] at hjen
    refine (le_of_eq ?_).trans (hjen.trans_eq ?_)
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [ENNReal.ofReal_toReal (q.apply_ne_top i)]
      by_cases hqi : q i = 0 <;> [simp [hqi];
        rw [propDist_toReal_ne hγ0 hγ1 hqn (Finset.ne_of_mem_erase hi),
          mul_div_cancel_right₀ _ (ENNReal.toReal_pos hqi (q.apply_ne_top i)).ne']]
    · exact Finset.sum_congr rfl fun i _ ↦ by rw [ENNReal.ofReal_toReal (q.apply_ne_top i)]

end MinimalDivergence

/-! ### Binary divergence profile and general constrained solution -/

section ProfileAndGeneralSolution

/-- Scalar $f$-divergence profile
$q_0 f(\gamma / q_0) + (1 - q_0) f((1 - \gamma) / (1 - q_0))$ along the proportional family. -/
noncomputable def propProfileReal (q0 : ℝ) (f : ℝ → ℝ) (γ : ℝ) : ℝ :=
  q0 * f (γ / q0) + (1 - q0) * f ((1 - γ) / (1 - q0))

/-- Definitional unfolding of `propProfileReal`. -/
theorem propProfileReal_def (q0 : ℝ) (f : ℝ → ℝ) (γ : ℝ) :
    propProfileReal q0 f γ = q0 * f (γ / q0) + (1 - q0) * f ((1 - γ) / (1 - q0)) := rfl

/-- Normalization of `propProfileReal` at `γ = q0` when `0 < q0 < 1` and `f 1 = 0`. -/
@[simp, grind =]
theorem propProfileReal_self {f : ℝ → ℝ} (hf1 : f 1 = 0) {q0 : ℝ}
    (hq0 : 0 < q0) (hq1 : q0 < 1) : propProfileReal q0 f q0 = 0 := by
  rw [propProfileReal_def, div_self hq0.ne', div_self (sub_ne_zero.mpr hq1.ne'), hf1, mul_zero,
    mul_zero, add_zero]

private lemma propProfileReal_nonneg {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    {q0 γ : ℝ} (hq0 : 0 < q0) (hq1 : q0 < 1) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    0 ≤ propProfileReal q0 f γ := by
  set a := InformationTheory.fDivSubgrad f
  have h1 := mul_le_mul_of_nonneg_left
    (InformationTheory.fDivSubgrad_spec hf hf1 (div_pos hγ0 hq0)) hq0.le
  have h2 := mul_le_mul_of_nonneg_left (InformationTheory.fDivSubgrad_spec hf hf1
    (div_pos (sub_pos.mpr hγ1) (sub_pos.mpr hq1))) (sub_pos.mpr hq1).le
  have hlin1 : q0 * (a * (γ / q0 - 1)) = a * (γ - q0) := by have := hq0.ne'; field_simp
  have hlin2 : (1 - q0) * (a * ((1 - γ) / (1 - q0) - 1)) = a * (q0 - γ) := by
    have := (sub_pos.mpr hq1).ne'; field_simp; ring
  rw [propProfileReal_def]; linarith

private lemma sum_propDist_f_eq_profile {V : Type*} [Fintype V] [DecidableEq V]
    (f : ℝ → ℝ) {q : PMF V} {n : V} (hq0 : 0 < (q n).toReal) (hq1 : (q n).toReal < 1)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    (∑ x : V, if q x = 0 then 0 else
      (q x).toReal * f (((propDist q n γ) x).toReal / (q x).toReal)) =
      propProfileReal (q n).toReal f γ := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ n)]
  have hqn_ne : q n ≠ 0 := fun h0 ↦ by rw [h0, ENNReal.toReal_zero] at hq0; exact lt_irrefl 0 hq0
  rw [ite_eq_right hqn_ne, propDist_toReal_self hγ0 hγ1 hq1]
  have hterm : ∀ x ∈ Finset.univ.erase n, (if q x = 0 then 0 else
      (q x).toReal * f (((propDist q n γ) x).toReal / (q x).toReal)) =
      (q x).toReal * f ((1 - γ) / (1 - (q n).toReal)) := fun x hx ↦ by
    by_cases hqx : q x = 0
    · simp [hqx]
    · rw [ite_eq_right hqx, propDist_toReal_ne hγ0 hγ1 hq1 (Finset.ne_of_mem_erase hx),
        mul_div_cancel_right₀ _ (ENNReal.toReal_pos hqx (q.apply_ne_top x)).ne']
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, sum_erase_toReal_eq_one_sub q n,
    propProfileReal_def]

/-- Interior divergence formula
`pmfFDiv f (propDist q n γ) q = ENNReal.ofReal (propProfileReal (q n).toReal f γ)` for
`0 < (q n).toReal < 1` and `γ ∈ (0, 1)`. -/
theorem pmfFDiv_propDist_eq_ofReal {V : Type*} [Fintype V] [DecidableEq V] {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    {q : PMF V} {n : V} (hq0 : 0 < (q n).toReal) (hq1 : (q n).toReal < 1)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 1) :
    InformationTheory.pmfFDiv f (propDist q n γ) q =
      ENNReal.ofReal (propProfileReal (q n).toReal f γ) := by
  have hsub : (propDist q n γ).support ⊆ q.support := propDist_support_subset (Or.inl hq0)
  set a := InformationTheory.fDivSubgrad f
  have ha : ∀ t > 0, a * (t - 1) ≤ f t := fun t ht ↦ InformationTheory.fDivSubgrad_spec hf hf1 ht
  rw [InformationTheory.pmfFDiv_eq_sum_fDivShifted hf hf1 ha hsub]
  let g : V → ℝ := fun x ↦ if q x = 0 then 0 else
    (q x).toReal * f (((propDist q n γ) x).toReal / (q x).toReal) -
      a * (((propDist q n γ) x).toReal - (q x).toReal)
  have hpt : ∀ x : V, 0 ≤ g x ∧
      q x * InformationTheory.fDivShifted f a (((propDist q n γ) x).toReal / (q x).toReal) =
        ENNReal.ofReal (g x) := fun x ↦ by
    by_cases hqx : q x = 0; · simp [g, hqx]
    have hq_pos : 0 < (q x).toReal := ENNReal.toReal_pos hqx (q.apply_ne_top x)
    have hr_pos : 0 < ((propDist q n γ) x).toReal / (q x).toReal := by
      by_cases hx : x = n
      · subst hx; rw [propDist_toReal_self hγ.1.le hγ.2.le hq1]; exact div_pos hγ.1 hq0
      · rw [propDist_toReal_ne hγ.1.le hγ.2.le hq1 hx, mul_div_cancel_right₀ _ hq_pos.ne']
        exact div_pos (sub_pos.mpr hγ.2) (sub_pos.mpr hq1)
    have hg_eq : g x = (q x).toReal * f (((propDist q n γ) x).toReal / (q x).toReal) -
        a * (((propDist q n γ) x).toReal - (q x).toReal) := ite_eq_right hqx
    have hid : (q x).toReal * (f (((propDist q n γ) x).toReal / (q x).toReal) -
        a * (((propDist q n γ) x).toReal / (q x).toReal - 1)) = g x := by
      rw [hg_eq]; have := hq_pos.ne'; field_simp
    refine ⟨hid ▸ mul_nonneg hq_pos.le (sub_nonneg.mpr (ha _ hr_pos)), ?_⟩
    rw [InformationTheory.fDivShifted_of_pos f a hr_pos]
    conv_lhs => enter [1]; rw [← ENNReal.ofReal_toReal (q.apply_ne_top x)]
    rw [← ENNReal.ofReal_mul hq_pos.le, hid]
  rw [Finset.sum_congr rfl fun x _ ↦ (hpt x).2, ← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ (hpt x).1]
  have hpt_lin : ∀ x : V, (if q x = 0 then 0 else
      a * (((propDist q n γ) x).toReal - (q x).toReal)) =
      a * (((propDist q n γ) x).toReal - (q x).toReal) := fun x ↦ by
    by_cases hqx : q x = 0
    · have hpx : propDist q n γ x = 0 := by_contra fun hne ↦
        (q.mem_support_iff x).mp (hsub ((propDist q n γ |>.mem_support_iff x).mpr hne)) hqx
      simp [hqx, hpx]
    · simp [hqx]
  have hcancel : (∑ x : V, if q x = 0 then 0 else
      a * (((propDist q n γ) x).toReal - (q x).toReal)) = 0 := by
    simp_rw [hpt_lin, ← Finset.mul_sum, Finset.sum_sub_distrib, PMF.sum_toReal_eq_one,
      sub_self, mul_zero]
  congr 1; rw [← sub_zero (propProfileReal _ _ _), ← hcancel,
    ← sum_propDist_f_eq_profile f hq0 hq1 hγ.1.le hγ.2.le, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun x _ ↦ by by_cases hqx : q x = 0 <;> simp [g, hqx]

/-- Closed-interval divergence formula
`pmfFDiv f (propDist q n γ) q = ENNReal.ofReal (propProfileReal (q n).toReal f γ)` for
`γ ∈ [0, 1]` when `Tendsto f (𝓝[>] 0) (𝓝 (f 0))`. -/
theorem pmfFDiv_propDist_eq_ofReal_of_tendsto {V : Type*} [Fintype V] [DecidableEq V]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    {q : PMF V} {n : V} (hq0 : 0 < (q n).toReal) (hq1 : (q n).toReal < 1)
    {γ : ℝ} (hγ : γ ∈ Set.Icc 0 1) :
    InformationTheory.pmfFDiv f (propDist q n γ) q =
      ENNReal.ofReal (propProfileReal (q n).toReal f γ) := by
  rw [InformationTheory.pmfFDiv_eq_ofReal_sum hf hf1 hcont0 (propDist_support_subset (Or.inl hq0)),
    sum_propDist_f_eq_profile f hq0 hq1 hγ.1 hγ.2]

/-- Monotonicity of `γ ↦ pmfFDiv f (propDist q n γ) q` on `[(q n).toReal, 1]`. -/
theorem monotoneOn_pmfFDiv_propDist {V : Type*} [Fintype V] [DecidableEq V] {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    {q : PMF V} {n : V} (hqn : (q n).toReal < 1) :
    MonotoneOn (fun γ ↦ InformationTheory.pmfFDiv f (propDist q n γ) q)
      (Set.Icc (q n).toReal 1) := by
  intro γ₁ hγ₁ γ₂ hγ₂ hle
  have h01_1 : 0 ≤ γ₁ ∧ γ₁ ≤ 1 := ⟨ENNReal.toReal_nonneg.trans hγ₁.1, hγ₁.2⟩
  have h01_2 : 0 ≤ γ₂ ∧ γ₂ ≤ 1 := ⟨ENNReal.toReal_nonneg.trans hγ₂.1, hγ₂.2⟩
  refine InformationTheory.pmfFDiv_le_of_between hf hf1 fun x ↦ ?_
  by_cases hx : x = n
  · subst hx
    rw [propDist_toReal_self h01_1.1 h01_1.2 hqn, propDist_toReal_self h01_2.1 h01_2.2 hqn]
    exact ⟨(min_le_right _ _).trans hγ₁.1, hle.trans (le_max_left _ _)⟩
  · rw [propDist_toReal_ne h01_1.1 h01_1.2 hqn hx, propDist_toReal_ne h01_2.1 h01_2.2 hqn hx]
    have hden : 0 < 1 - (q n).toReal := sub_pos.mpr hqn
    have hr1 := div_le_div_of_nonneg_right (by linarith : 1 - γ₂ ≤ 1 - γ₁) hden.le
    have hr2 : (1 - γ₁) / (1 - (q n).toReal) ≤ 1 := (div_le_one hden).mpr (by linarith [hγ₁.1])
    have h_hi : ((1 - γ₁) / (1 - (q n).toReal)) * (q x).toReal ≤ (q x).toReal := by
      simpa using mul_le_mul_of_nonneg_right hr2 (ENNReal.toReal_nonneg (a := q x))
    exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right hr1 ENNReal.toReal_nonneg),
      h_hi.trans (le_max_right _ _)⟩

/-- Strict monotonicity of the profile `propProfileReal q0 f` on `[q0, 1)` when `f` is strictly
convex on `(0, ∞)`. -/
theorem strictMonoOn_propProfileReal_Ico {f : ℝ → ℝ}
    (hscvx : StrictConvexOn ℝ (Set.Ioi 0) f) {q0 : ℝ} (hq0 : 0 < q0) (hq1 : q0 < 1) :
    StrictMonoOn (propProfileReal q0 f) (Set.Ico q0 1) := by
  intro γ₁ hγ₁ γ₂ hγ₂ hlt
  have h1q0 : 0 < 1 - q0 := sub_pos.mpr hq1
  set u₂ : ℝ := (1 - γ₂) / (1 - q0); set u₁ : ℝ := (1 - γ₁) / (1 - q0)
  set v₁ : ℝ := γ₁ / q0; set v₂ : ℝ := γ₂ / q0
  have hu₂_pos : 0 < u₂ := div_pos (sub_pos.mpr hγ₂.2) h1q0
  have hv₂_pos : 0 < v₂ := div_pos ((hq0.trans_le hγ₁.1).trans hlt) hq0
  have hu₂₁ : u₂ < u₁ := div_lt_div_of_pos_right (by linarith) h1q0
  have hv₁₂ : v₁ < v₂ := div_lt_div_of_pos_right hlt hq0
  have hu₁v₁ : u₁ ≤ v₁ := ((div_le_one h1q0).mpr (by linarith [hγ₁.1])).trans
    ((one_le_div hq0).mpr hγ₁.1)
  have hslope : (f u₁ - f u₂) / (u₁ - u₂) < (f v₂ - f v₁) / (v₂ - v₁) := by
    rcases eq_or_lt_of_le hu₁v₁ with heq | hlt1
    · simpa [slope_def_field, neg_div_neg_eq, heq] using
        hscvx.slope_strict_mono_adjacent hu₂_pos hv₂_pos (heq ▸ hu₂₁) hv₁₂
    · have hu₁_pos : 0 < u₁ := hu₂_pos.trans hu₂₁
      simpa [slope_def_field] using
        (hscvx.slope_strict_mono_adjacent hu₂_pos (hu₁_pos.trans hlt1) hu₂₁ hlt1).trans
          (hscvx.slope_strict_mono_adjacent hu₁_pos hv₂_pos hlt1 hv₁₂)
  have hu_diff : u₁ - u₂ = (γ₂ - γ₁) / (1 - q0) := by dsimp [u₁, u₂]; rw [← sub_div]; ring_nf
  have hv_diff : v₂ - v₁ = (γ₂ - γ₁) / q0 := by dsimp [v₁, v₂]; rw [← sub_div]
  rw [hu_diff, hv_diff, div_div_eq_mul_div, div_div_eq_mul_div,
    div_lt_div_iff_of_pos_right (sub_pos.mpr hlt)] at hslope
  rw [propProfileReal_def, propProfileReal_def]
  change q0 * f v₁ + (1 - q0) * f u₁ < q0 * f v₂ + (1 - q0) * f u₂; linarith

/-- Strict monotonicity of the profile `propProfileReal q0 f` on `[q0, 1]` when `f` is strictly
convex on `(0, ∞)` and right-continuous at `0`. -/
theorem strictMonoOn_propProfileReal_Icc {f : ℝ → ℝ}
    (hscvx : StrictConvexOn ℝ (Set.Ioi 0) f)
    (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0))) {q0 : ℝ} (hq0 : 0 < q0) (hq1 : q0 < 1) :
    StrictMonoOn (propProfileReal q0 f) (Set.Icc q0 1) := by
  intro γ₁ hγ₁ γ₂ hγ₂ hlt
  rcases eq_or_lt_of_le hγ₂.2 with rfl | hγ₂_lt; swap
  · exact strictMonoOn_propProfileReal_Ico hscvx hq0 hq1
      ⟨hγ₁.1, hlt.trans hγ₂_lt⟩ ⟨hγ₂.1, hγ₂_lt⟩ hlt
  set γ' : ℝ := (γ₁ + 1) / 2
  have hγ₁_lt : γ₁ < γ' := by dsimp [γ']; linarith
  have hγ'_lt : γ' < 1 := by dsimp [γ']; linarith
  have hf_cont : ContinuousOn f (Set.Ioi 0) := by simpa using hscvx.convexOn.continuousOn_interior
  have ht1 : Tendsto (fun t : ℝ ↦ q0 * f (t / q0)) (𝓝[<] 1) (𝓝 (q0 * f (1 / q0))) :=
    tendsto_const_nhds.mul
      ((hf_cont.continuousAt (Ioi_mem_nhds (one_div_pos.mpr hq0))).tendsto.comp
        (((continuous_id.div_const q0).continuousAt (x := 1)).tendsto.mono_left
          nhdsWithin_le_nhds))
  have hc : Continuous (fun t : ℝ ↦ (1 - t) / (1 - q0)) := by fun_prop
  have ht2 : Tendsto (fun t : ℝ ↦ (1 - q0) * f ((1 - t) / (1 - q0))) (𝓝[<] 1)
      (𝓝 ((1 - q0) * f 0)) := tendsto_const_nhds.mul (hcont0.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using (hc.continuousAt (x := 1)).tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun t ht ↦ div_pos (sub_pos.mpr ht) (sub_pos.mpr hq1))))
  have ht : Tendsto (propProfileReal q0 f) (𝓝[<] 1) (𝓝 (propProfileReal q0 f 1)) := by
    change Tendsto (fun t : ℝ ↦ q0 * f (t / q0) + (1 - q0) * f ((1 - t) / (1 - q0)))
      (𝓝[<] 1) (𝓝 (q0 * f (1 / q0) + (1 - q0) * f ((1 - 1) / (1 - q0))))
    simpa [sub_self, zero_div] using ht1.add ht2
  refine (strictMonoOn_propProfileReal_Ico hscvx hq0 hq1 ⟨hγ₁.1, hlt⟩
    ⟨hγ₁.1.trans hγ₁_lt.le, hγ'_lt⟩ hγ₁_lt).trans_le
    (ge_of_tendsto ht (eventually_nhdsWithin_iff.mpr ?_))
  filter_upwards [Ioi_mem_nhds hγ'_lt] with t ht' hlt1
  exact (strictMonoOn_propProfileReal_Ico hscvx hq0 hq1
    ⟨hγ₁.1.trans hγ₁_lt.le, hγ'_lt⟩ ⟨hγ₁.1.trans (hγ₁_lt.trans ht').le, hlt1⟩ ht').le

/-- Optimal probability threshold $\gamma^* \in [q(n), 1]$ maximizing the mass assigned to $n$
within the $f$-divergence ball of radius `ENNReal.ofReal δ`. -/
noncomputable def optGamma {V : Type*} [Fintype V] [DecidableEq V]
    (q : PMF V) (f : ℝ → ℝ) (δ : ℝ) (n : V) : ℝ :=
  sSup {γ ∈ Set.Icc (q n).toReal 1 | InformationTheory.pmfFDiv f (propDist q n γ) q ≤
    ENNReal.ofReal δ}

/-- Definitional unfolding of `optGamma`. -/
theorem optGamma_def {V : Type*} [Fintype V] [DecidableEq V]
    (q : PMF V) (f : ℝ → ℝ) (δ : ℝ) (n : V) :
    optGamma q f δ n = sSup {γ ∈ Set.Icc (q n).toReal 1 |
      InformationTheory.pmfFDiv f (propDist q n γ) q ≤ ENNReal.ofReal δ} := rfl

private lemma optGamma_set_nonempty {V : Type*} [Fintype V] [DecidableEq V]
    {f : ℝ → ℝ} (hf1 : f 1 = 0) (q : PMF V) (δ : ℝ) (n : V) :
    {γ ∈ Set.Icc (q n).toReal 1 |
      InformationTheory.pmfFDiv f (propDist q n γ) q ≤ ENNReal.ofReal δ}.Nonempty :=
  ⟨(q n).toReal, ⟨le_rfl, q.isProbDist_toProbDist.le_one n⟩,
    by rw [propDist_self_prob, InformationTheory.pmfFDiv_self hf1 q]; exact zero_le⟩

private lemma optGamma_set_bddAbove {V : Type*} [Fintype V] [DecidableEq V]
    (q : PMF V) (f : ℝ → ℝ) (δ : ℝ) (n : V) :
    BddAbove {γ ∈ Set.Icc (q n).toReal 1 |
      InformationTheory.pmfFDiv f (propDist q n γ) q ≤ ENNReal.ofReal δ} :=
  ⟨1, fun _ hγ ↦ hγ.1.2⟩

/-- Bounds `optGamma q f δ n ∈ [(q n).toReal, 1]` whenever `f 1 = 0`. -/
theorem optGamma_mem_Icc {V : Type*} [Fintype V] [DecidableEq V]
    {f : ℝ → ℝ} (hf1 : f 1 = 0) (q : PMF V) (δ : ℝ) (n : V) :
    optGamma q f δ n ∈ Set.Icc (q n).toReal 1 := by
  rw [optGamma_def]
  exact ⟨le_csSup (optGamma_set_bddAbove q f δ n) ⟨⟨le_rfl, q.isProbDist_toProbDist.le_one n⟩,
      by rw [propDist_self_prob, InformationTheory.pmfFDiv_self hf1 q]; exact zero_le⟩,
    csSup_le (optGamma_set_nonempty hf1 q δ n) fun _ hγ ↦ hγ.1.2⟩

private lemma continuous_propDistWeights {V : Type*} [DecidableEq V]
    (q : PMF V) (n : V) : Continuous (propDistWeights q n) := by
  rw [continuous_pi_iff]; intro i; by_cases hi : i = n
  · subst hi; simp only [propDistWeights_self]; exact continuous_id
  · simp_rw [propDistWeights_ne q _ hi]
    exact ((continuous_const.sub continuous_id).div_const _).mul continuous_const

private lemma optGamma_continuousOn_profile {V : Type*} [Fintype V] [DecidableEq V]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    {q : PMF V} {n : V} (hq0 : 0 < (q n).toReal) (hq1 : (q n).toReal < 1) :
    ContinuousOn (fun γ ↦ InformationTheory.pmfFDiv f (propDist q n γ) q)
      (Set.Icc (q n).toReal 1) := by
  have hmaps : Set.MapsTo (propDistWeights q n) (Set.Icc (q n).toReal 1)
      {p : V → ℝ | ProbabilityTheory.IsProbDist p ∧ ∀ x, q x = 0 → p x = 0} := fun γ hγ ↦ by
    refine ⟨isProbDist_propDistWeights (ENNReal.toReal_nonneg.trans hγ.1) hγ.2 hq1, fun x hqx ↦ ?_⟩
    have hxn : x ≠ n := fun h ↦ by
      subst h; rw [hqx, ENNReal.toReal_zero] at hq0; exact lt_irrefl 0 hq0
    simp [propDistWeights_ne q γ hxn, hqx]
  refine ((InformationTheory.continuousOn_pmfFDiv_probDist hf hf1 q).comp
    (continuous_propDistWeights q n).continuousOn hmaps).congr fun γ hγ ↦ ?_
  rw [Function.comp_apply, propDist_eq_toPMF (ENNReal.toReal_nonneg.trans hγ.1) hγ.2 hq1,
    InformationTheory.pmfFDiv_toPMF_eq_sum f
      (isProbDist_propDistWeights (ENNReal.toReal_nonneg.trans hγ.1) hγ.2 hq1) (hmaps hγ).2]

/-- Feasibility attainment: `propDist q n (optGamma q f δ n)` always satisfies the $f$-divergence
constraint `≤ ENNReal.ofReal δ`. -/
theorem pmfFDiv_propDist_optGamma_le {V : Type*} [Fintype V] [DecidableEq V]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) (q : PMF V) (δ : ℝ) (n : V) :
    InformationTheory.pmfFDiv f (propDist q n (optGamma q f δ n)) q ≤ ENNReal.ofReal δ := by
  have hqn_le : (q n).toReal ≤ 1 := q.isProbDist_toProbDist.le_one n
  rcases eq_or_lt_of_le hqn_le with hq1 | hq1
  · have hmem := optGamma_mem_Icc hf1 q δ n; rw [hq1] at hmem
    rw [le_antisymm hmem.2 hmem.1, propDist_one, ← pmf_eq_pure_of_toReal_eq_one hq1,
      InformationTheory.pmfFDiv_self hf1 q]; exact zero_le
  rcases (ENNReal.toReal_nonneg (a := q n)).eq_or_lt with hq0_eq | hq0
  · have hqn0 : q n = 0 :=
      ((ENNReal.toReal_eq_zero_iff (q n)).mp hq0_eq.symm).resolve_right (q.apply_ne_top n)
    have hset : {γ ∈ Set.Icc (q n).toReal 1 |
        InformationTheory.pmfFDiv f (propDist q n γ) q ≤ ENNReal.ofReal δ} = {0} := by
      ext γ; simp only [← hq0_eq, mem_ofPred_eq, mem_Icc, mem_singleton_iff]
      refine ⟨fun ⟨⟨h0, h1⟩, hle⟩ ↦ by_contra fun hne ↦ ?_, fun h ↦ ?_⟩
      · have hn_supp : n ∈ (propDist q n γ).support := by
          rw [PMF.mem_support_iff, propDist_apply_self h0 h1 hq1, ne_eq, ENNReal.ofReal_eq_zero]
          exact not_le.mpr (lt_of_le_of_ne h0 (Ne.symm hne))
        rw [InformationTheory.pmfFDiv_of_not_support_subset f fun hsub ↦
          (q.mem_support_iff n).mp (hsub hn_supp) hqn0] at hle
        exact not_lt_of_ge hle ENNReal.ofReal_lt_top
      · subst h; exact ⟨⟨le_rfl, zero_le_one⟩, by
          rw [hq0_eq, propDist_self_prob, InformationTheory.pmfFDiv_self hf1 q]; exact zero_le⟩
    rw [optGamma_def, hset, csSup_singleton, hq0_eq, propDist_self_prob,
      InformationTheory.pmfFDiv_self hf1 q]; exact zero_le
  · have hS_closed : IsClosed (Set.Icc (q n).toReal 1 ∩
        (fun γ ↦ InformationTheory.pmfFDiv f (propDist q n γ) q) ⁻¹' Set.Iic (ENNReal.ofReal δ)) :=
      (optGamma_continuousOn_profile hf hf1 hq0 hq1).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_Iic
    exact (hS_closed.csSup_mem (optGamma_set_nonempty hf1 q δ n)
      (optGamma_set_bddAbove q f δ n)).2

/-- Equality at the divergence boundary whenever `0 < (q n).toReal` and `optGamma q f δ n < 1`. -/
theorem optGamma_eq_root_of_lt_one {V : Type*} [Fintype V] [DecidableEq V]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    {q : PMF V} {δ : ℝ} {n : V} (hq0 : 0 < (q n).toReal) (hlt : optGamma q f δ n < 1) :
    InformationTheory.pmfFDiv f (propDist q n (optGamma q f δ n)) q = ENNReal.ofReal δ := by
  have hmem := optGamma_mem_Icc hf1 q δ n
  refine le_antisymm (pmfFDiv_propDist_optGamma_le hf hf1 q δ n) ?_
  by_contra hlt_div
  have hcont := optGamma_continuousOn_profile hf hf1 hq0 (hmem.1.trans_lt hlt) _ hmem
  obtain ⟨ε, _, hε⟩ := Metric.mem_nhdsWithin_iff.mp
    (hcont.preimage_mem_nhdsWithin (isOpen_Iio.mem_nhds (lt_of_not_ge hlt_div)))
  set γ' : ℝ := min 1 (optGamma q f δ n + ε / 2)
  have hopt_lt : optGamma q f δ n < γ' := lt_min hlt (by linarith)
  have hγ'_mem : γ' ∈ Set.Icc (q n).toReal 1 := ⟨hmem.1.trans hopt_lt.le, min_le_left _ _⟩
  exact not_lt_of_ge (le_csSup (optGamma_set_bddAbove q f δ n) ⟨hγ'_mem, (hε ⟨by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hopt_lt)]
    linarith [min_le_right 1 (optGamma q f δ n + ε / 2)], hγ'_mem⟩).le⟩) hopt_lt

/-- Scalar equation `propProfileReal (q n).toReal f (optGamma q f δ n) = δ` whenever
`0 < (q n).toReal`, `0 ≤ δ`, and `optGamma q f δ n < 1`. -/
theorem propProfileReal_optGamma_eq {V : Type*} [Fintype V] [DecidableEq V]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    {q : PMF V} {δ : ℝ} {n : V} (hq0 : 0 < (q n).toReal) (hδ : 0 ≤ δ)
    (hlt : optGamma q f δ n < 1) : propProfileReal (q n).toReal f (optGamma q f δ n) = δ := by
  have hmem := optGamma_mem_Icc hf1 q δ n
  have hq1 : (q n).toReal < 1 := hmem.1.trans_lt hlt
  have hγ_mem : optGamma q f δ n ∈ Set.Ioo 0 1 := ⟨hq0.trans_le hmem.1, hlt⟩
  have heq := optGamma_eq_root_of_lt_one hf hf1 hq0 hlt
  rw [pmfFDiv_propDist_eq_ofReal hf hf1 hq0 hq1 hγ_mem] at heq
  exact (ENNReal.ofReal_eq_ofReal_iff
    (propProfileReal_nonneg hf hf1 hq0 hq1 hγ_mem.1 hγ_mem.2) hδ).mp heq

/-- Uniqueness of `optGamma q f δ n` as a root of `propProfileReal (q n).toReal f γ = δ` in
`[(q n).toReal, 1)` when `f` is strictly convex on `(0, ∞)` and `ENNReal.ofReal δ` lies strictly
below the point-mass divergence `pmfFDiv f (PMF.pure n) q`. -/
theorem optGamma_unique_root_Ico {V : Type*} [Fintype V] [DecidableEq V]
    {f : ℝ → ℝ} (hscvx : StrictConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    {q : PMF V} {δ : ℝ} {n : V} (hq0 : 0 < (q n).toReal) (hδ : 0 ≤ δ)
    (hlt_div : ENNReal.ofReal δ < InformationTheory.pmfFDiv f (PMF.pure n) q) :
    optGamma q f δ n < 1 ∧ propProfileReal (q n).toReal f (optGamma q f δ n) = δ ∧
      ∀ γ ∈ Set.Ico (q n).toReal 1,
        propProfileReal (q n).toReal f γ = δ ↔ γ = optGamma q f δ n := by
  have hmem := optGamma_mem_Icc hf1 q δ n
  have hlt : optGamma q f δ n < 1 := lt_of_le_of_ne hmem.2 fun h1 ↦ by
    have hfeas := pmfFDiv_propDist_optGamma_le hscvx.convexOn hf1 q δ n
    rw [h1, propDist_one] at hfeas; exact not_lt_of_ge hfeas hlt_div
  have hroot := propProfileReal_optGamma_eq hscvx.convexOn hf1 hq0 hδ hlt
  refine ⟨hlt, hroot, fun γ hγ ↦ ⟨fun heq ↦ ?_, fun h ↦ h ▸ hroot⟩⟩
  exact (strictMonoOn_propProfileReal_Ico hscvx hq0 (hmem.1.trans_lt hlt)).injOn
    hγ ⟨hmem.1, hlt⟩ (heq.trans hroot.symm)

/-- Uniqueness of `optGamma q f δ n` as a root of `propProfileReal (q n).toReal f γ = δ` on the
full closed interval `[(q n).toReal, 1]` when `f` is strictly convex on `(0, ∞)` and
right-continuous at `0`. -/
theorem optGamma_unique_root {V : Type*} [Fintype V] [DecidableEq V]
    {f : ℝ → ℝ} (hscvx : StrictConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    {q : PMF V} {δ : ℝ} {n : V} (hq0 : 0 < (q n).toReal) (hδ : 0 ≤ δ)
    (hlt_div : ENNReal.ofReal δ < InformationTheory.pmfFDiv f (PMF.pure n) q) :
    optGamma q f δ n < 1 ∧ propProfileReal (q n).toReal f (optGamma q f δ n) = δ ∧
      ∀ γ ∈ Set.Icc (q n).toReal 1,
        propProfileReal (q n).toReal f γ = δ ↔ γ = optGamma q f δ n := by
  obtain ⟨hlt, hroot, _⟩ := optGamma_unique_root_Ico hscvx hf1 hq0 hδ hlt_div
  have hmem := optGamma_mem_Icc hf1 q δ n
  refine ⟨hlt, hroot, fun γ hγ ↦ ⟨fun heq ↦ ?_, fun h ↦ h ▸ hroot⟩⟩
  exact (strictMonoOn_propProfileReal_Icc hscvx hcont0 hq0 (hmem.1.trans_lt hlt)).injOn
    hγ hmem (heq.trans hroot.symm)

/-- **General constrained optimality**: for any convex generator `f` on `(0, ∞)` with `f 1 = 0`,
any draft and verifier distributions `p q : PMF V`, any tolerance `δ : ℝ`, and any token `n : V`,
`propDist q n (optGamma q f δ n)` is $f$-divergence feasible and maximizes `acceptObjective p · n`
over all $f$-divergence feasible target distributions. -/
theorem general_solution_isOptimal {V : Type*} [Fintype V] [DecidableEq V]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (p q : PMF V) (δ : ℝ) (n : V) :
    let hStar := propDist q n (optGamma q f δ n)
    IsFeasibleDiv q f δ hStar ∧
      ∀ h : PMF V, IsFeasibleDiv q f δ h → acceptObjective p h n ≤ acceptObjective p hStar n := by
  refine ⟨pmfFDiv_propDist_optGamma_le hf hf1 q δ n, fun h hh_feas ↦ acceptObjective_mono p ?_⟩
  have hqn_le : (q n).toReal ≤ 1 := q.isProbDist_toProbDist.le_one n
  rcases eq_or_lt_of_le hqn_le with hq1 | hq1
  · have hmem := optGamma_mem_Icc hf1 q δ n; rw [hq1] at hmem
    rw [le_antisymm hmem.2 hmem.1, propDist_one, PMF.pure_apply]
    simp only [↓reduceIte, ENNReal.toReal_one]; exact h.isProbDist_toProbDist.le_one n
  · have hmem := optGamma_mem_Icc hf1 q δ n
    rw [propDist_toReal_self (ENNReal.toReal_nonneg.trans hmem.1) hmem.2 hq1]
    rcases le_or_gt (h n).toReal (q n).toReal with hle | hlt
    · exact hle.trans hmem.1
    · exact le_csSup (optGamma_set_bddAbove q f δ n)
        ⟨⟨hlt.le, h.isProbDist_toProbDist.le_one n⟩,
          (pmfFDiv_propDist_le hf hf1 hq1 h).trans hh_feas⟩

end ProfileAndGeneralSolution

/-! ### Source discrepancy witnesses on `Fin 2` -/

section Counterexamples

private lemma binaryPrior_toReal_zero {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ((ProbabilityTheory.isProbDist_binaryPrior hp0 hp1).toPMF 0).toReal = p := by
  rw [ProbabilityTheory.IsProbDist.toReal_toPMF_apply, ProbabilityTheory.binaryPrior_zero]

/-- For KL divergence `f(t) = t * log t`, uniform `q = (1/2, 1/2)` on `Fin 2`, `n = 0`, and
`δ = 1`, the scalar profile equation `propProfileReal (1/2) f γ = 1` has no root in `[1/2, 1]`
(and for `γ > 1`, `(1 - γ)/(1 - 1/2) < 0` leaves `[0, ∞)`), whereas `optGamma q f 1 0 = 1`
gives the optimal solution `PMF.pure 0`. -/
theorem theorem2_kl_no_root_counterexample :
    let q : PMF (Fin 2) :=
      (ProbabilityTheory.isProbDist_binaryPrior (p := (1 / 2 : ℝ))
        (by norm_num) (by norm_num)).toPMF
    let f : ℝ → ℝ := fun t ↦ t * Real.log t
    ConvexOn ℝ (Set.Ioi 0) f ∧ f 1 = 0 ∧
      (∀ γ ∈ Set.Icc (1 / 2 : ℝ) 1, propProfileReal (1 / 2) f γ < 1) ∧
      (∀ γ : ℝ, 1 < γ → (1 - γ) / (1 - (1 / 2 : ℝ)) < 0) ∧
      optGamma q f 1 0 = 1 ∧ propDist q 0 (optGamma q f 1 0) = PMF.pure 0 ∧
      ∀ p : PMF (Fin 2), IsFeasibleDiv q f 1 (propDist q 0 (optGamma q f 1 0)) ∧
        ∀ h : PMF (Fin 2), IsFeasibleDiv q f 1 h →
          acceptObjective p h 0 ≤ acceptObjective p (propDist q 0 (optGamma q f 1 0)) 0 := by
  let q : PMF (Fin 2) :=
    (ProbabilityTheory.isProbDist_binaryPrior (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).toPMF
  let f : ℝ → ℝ := fun t ↦ t * Real.log t
  have hcvx : ConvexOn ℝ (Set.Ioi (0 : ℝ)) f :=
    convexOn_mul_log.subset (Ioi_subset_Ici le_rfl) (convex_Ioi (0 : ℝ))
  have hf1 : f 1 = 0 := by simp [f]
  have hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := by
    simpa [f] using (Real.continuous_mul_log.continuousAt (x := 0)).tendsto.mono_left
      nhdsWithin_le_nhds
  have hq0 : (q 0).toReal = 1 / 2 := binaryPrior_toReal_zero (by norm_num) (by norm_num)
  have hprof1 : propProfileReal (1 / 2) f 1 = Real.log 2 := by
    simp only [propProfileReal_def, f]; norm_num [Real.log_zero]; ring
  have hlog2 : Real.log 2 < 1 :=
    (Real.log_lt_log zero_lt_two (by linarith [Real.add_one_lt_exp (one_ne_zero)])).trans_eq
      (Real.log_exp 1)
  have hdiv : ∀ γ ∈ Set.Icc (1 / 2 : ℝ) 1,
      InformationTheory.pmfFDiv f (propDist q 0 γ) q =
        ENNReal.ofReal (propProfileReal (1 / 2) f γ) := fun γ hγ ↦ by
    rw [pmfFDiv_propDist_eq_ofReal_of_tendsto hcvx hf1 hcont0
      (by rw [hq0]; norm_num) (by rw [hq0]; norm_num) ⟨by linarith [hγ.1], hγ.2⟩, hq0]
  have hprof_lt : ∀ γ ∈ Set.Icc (1 / 2 : ℝ) 1, propProfileReal (1 / 2) f γ < 1 := fun γ hγ ↦ by
    have hle := monotoneOn_pmfFDiv_propDist hcvx hf1 (q := q) (n := 0) (by rw [hq0]; norm_num)
      (by rw [hq0]; exact hγ) ⟨by rw [hq0]; norm_num, le_rfl⟩ hγ.2
    dsimp only at hle; rw [hdiv γ hγ, hdiv 1 ⟨by norm_num, le_rfl⟩, hprof1] at hle
    exact ((ENNReal.ofReal_le_ofReal_iff (Real.log_pos (by norm_num)).le).mp hle).trans_lt hlog2
  have hopt : optGamma q f 1 0 = 1 := le_antisymm (optGamma_mem_Icc hf1 q 1 0).2
    (le_csSup (optGamma_set_bddAbove q f 1 0) ⟨⟨by rw [hq0]; norm_num, le_rfl⟩,
      by rw [hdiv 1 ⟨by norm_num, le_rfl⟩, hprof1]; exact ENNReal.ofReal_le_ofReal hlog2.le⟩)
  refine ⟨hcvx, hf1, hprof_lt, fun γ hγ ↦ div_neg_of_neg_of_pos (sub_neg.mpr hγ) (by norm_num),
    hopt, by rw [hopt, propDist_one], fun p ↦ general_solution_isOptimal hcvx hf1 p q 1 0⟩

/-- For the flat-bottom convex generator `f(t) = max 0 (|t - 1| - 1/2)`, uniform `q = (1/2, 1/2)`,
draft `p = (3/4, 1/4)`, `n = 0`, and `δ = 0`, the root `γ = 1/2` of `propProfileReal (1/2) f γ = 0`
yields smaller acceptance objective `2/3` than `optGamma q f 0 0 = 3/4` (which yields `1`). -/
theorem theorem2_flat_convex_suboptimal_root :
    let f : ℝ → ℝ := fun t ↦ max 0 (|t - 1| - 1 / 2)
    let q : PMF (Fin 2) :=
      (ProbabilityTheory.isProbDist_binaryPrior (p := (1 / 2 : ℝ))
        (by norm_num) (by norm_num)).toPMF
    let p : PMF (Fin 2) :=
      (ProbabilityTheory.isProbDist_binaryPrior (p := (3 / 4 : ℝ))
        (by norm_num) (by norm_num)).toPMF
    ConvexOn ℝ (Set.Ioi 0) f ∧ f 1 = 0 ∧ propProfileReal (1 / 2) f (1 / 2) = 0 ∧
      IsFeasibleDiv q f 0 (propDist q 0 (1 / 2)) ∧ optGamma q f 0 0 = 3 / 4 ∧
      acceptObjective p (propDist q 0 (1 / 2)) 0 = 2 / 3 ∧
      acceptObjective p (propDist q 0 (optGamma q f 0 0)) 0 = 1 ∧
      acceptObjective p (propDist q 0 (1 / 2)) 0 <
        acceptObjective p (propDist q 0 (optGamma q f 0 0)) 0 := by
  let f : ℝ → ℝ := fun t ↦ max 0 (|t - 1| - 1 / 2)
  let q : PMF (Fin 2) :=
    (ProbabilityTheory.isProbDist_binaryPrior (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).toPMF
  let p : PMF (Fin 2) :=
    (ProbabilityTheory.isProbDist_binaryPrior (p := (3 / 4 : ℝ)) (by norm_num) (by norm_num)).toPMF
  have hcvx : ConvexOn ℝ (Set.Ioi (0 : ℝ)) f := by
    refine ⟨convex_Ioi 0, fun x _ y _ u v hu hv huv ↦ max_le
      (by simp only [smul_eq_mul]
          exact add_nonneg (mul_nonneg hu (le_max_left _ _)) (mul_nonneg hv (le_max_left _ _))) ?_⟩
    simp only [smul_eq_mul]
    have habs : |u * x + v * y - 1| ≤ u * |x - 1| + v * |y - 1| := by
      have hsub : u * x + v * y - 1 = u * (x - 1) + v * (y - 1) := by linear_combination huv
      rw [hsub]; refine (abs_add_le _ _).trans_eq ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg hv]
    nlinarith [le_max_right (0 : ℝ) (|x - 1| - 1 / 2), le_max_right (0 : ℝ) (|y - 1| - 1 / 2)]
  have hf1 : f 1 = 0 := by simp [f]
  have hc : Continuous f := by dsimp [f]; fun_prop
  have hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) :=
    (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hq0 : (q 0).toReal = 1 / 2 := binaryPrior_toReal_zero (by norm_num) (by norm_num)
  have hp0 : (p 0).toReal = 3 / 4 := binaryPrior_toReal_zero (by norm_num) (by norm_num)
  have hp0_ne : p 0 ≠ 0 := fun h0 ↦ by rw [h0, ENNReal.toReal_zero] at hp0; norm_num at hp0
  have hprof : ∀ γ ∈ Set.Icc (1 / 2 : ℝ) 1,
      propProfileReal (1 / 2) f γ = max 0 (2 * γ - 3 / 2) := fun γ hγ ↦ by
    have heq1 : γ / (1 / 2) - 1 = 2 * γ - 1 := by ring
    have heq2 : (1 - γ) / (1 - (1 / 2 : ℝ)) - 1 = -(2 * γ - 1) := by ring
    have hhalf : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
    have hlin : (2 * γ - 1) - 1 / 2 = 2 * γ - 3 / 2 := by ring
    rw [propProfileReal_def]; dsimp [f]
    rw [heq1, heq2, abs_neg, abs_of_nonneg (by linarith [hγ.1]), hlin, hhalf, ← add_mul]; norm_num
  have hdiv : ∀ γ ∈ Set.Icc (1 / 2 : ℝ) 1,
      InformationTheory.pmfFDiv f (propDist q 0 γ) q = ENNReal.ofReal (max 0 (2 * γ - 3 / 2)) :=
    fun γ hγ ↦ by rw [pmfFDiv_propDist_eq_ofReal_of_tendsto hcvx hf1 hcont0
      (by rw [hq0]; norm_num) (by rw [hq0]; norm_num) ⟨by linarith [hγ.1], hγ.2⟩, hq0, hprof γ hγ]
  have hset_eq : {γ ∈ Set.Icc (q 0).toReal 1 |
      InformationTheory.pmfFDiv f (propDist q 0 γ) q ≤ ENNReal.ofReal 0} =
      Set.Icc (1 / 2 : ℝ) (3 / 4) := by
    ext γ; simp only [mem_ofPred_eq, mem_Icc, hq0, ENNReal.ofReal_zero, nonpos_iff_eq_zero]
    refine ⟨fun ⟨hγ, h0⟩ ↦ ?_, fun hγ ↦ ⟨⟨hγ.1, by linarith [hγ.2]⟩, ?_⟩⟩
    · rw [hdiv γ hγ, ENNReal.ofReal_eq_zero] at h0
      exact ⟨hγ.1, by linarith [le_max_right (0 : ℝ) (2 * γ - 3 / 2)]⟩
    · rw [hdiv γ ⟨hγ.1, by linarith [hγ.2]⟩, ENNReal.ofReal_eq_zero]
      exact max_le le_rfl (by linarith [hγ.2])
  have hopt : optGamma q f 0 0 = 3 / 4 := by rw [optGamma_def, hset_eq, csSup_Icc (by norm_num)]
  have hprop_half : propDist q 0 (1 / 2) = q := by
    have hq_half : (1 / 2 : ℝ) = (q 0).toReal := hq0.symm; rw [hq_half, propDist_self_prob]
  have hobj_half : acceptObjective p (propDist q 0 (1 / 2)) 0 = 2 / 3 := by
    rw [acceptObjective_of_ne_zero _ hp0_ne,
      propDist_toReal_self (by norm_num) (by norm_num) (by rw [hq0]; norm_num), hp0]; norm_num
  have hobj_opt : acceptObjective p (propDist q 0 (optGamma q f 0 0)) 0 = 1 := by
    rw [acceptObjective_of_ne_zero _ hp0_ne, hopt,
      propDist_toReal_self (by norm_num) (by norm_num) (by rw [hq0]; norm_num), hp0]; norm_num
  refine ⟨hcvx, hf1, by rw [hprof (1 / 2) ⟨le_rfl, by norm_num⟩]; norm_num,
    by rw [isFeasibleDiv_iff, hprop_half, InformationTheory.pmfFDiv_self hf1 q]; exact zero_le,
    hopt, hobj_half, hobj_opt, by rw [hobj_half, hobj_opt]; norm_num⟩

/-- For the flat-bottom convex generator `f(t) = max 0 (|t - 1| - 1/2)`, uniform weights
`q = (1/2, 1/2)` on `Fin 2`, `S = Finset.univ`, and `α = 3/4`, the non-proportional allocation
`h = (5/16, 7/16)` attains the same subset sum `0` as `h* = (3/8, 3/8)`, refuting uniqueness in
Lemma 1 without strict convexity. -/
theorem lemma1_flat_convex_nonunique_counterexample :
    let f : ℝ → ℝ := fun t ↦ max 0 (|t - 1| - 1 / 2)
    let S : Finset (Fin 2) := Finset.univ
    let q : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let h : Fin 2 → ℝ := fun i ↦ if i = 0 then 5 / 16 else 7 / 16
    let hStar : Fin 2 → ℝ := fun i ↦ ((3 / 4 : ℝ) / ∑ j ∈ S, q j) * q i
    ConvexOn ℝ (Set.Ici 0) f ∧ f 1 = 0 ∧ (∀ i ∈ S, 0 ≤ q i) ∧ 0 < ∑ i ∈ S, q i ∧
      (∀ i ∈ S, 0 ≤ h i) ∧ (∑ i ∈ S, h i = 3 / 4) ∧
      (∑ i ∈ S, q i * f (h i / q i) = ∑ i ∈ S, q i * f (hStar i / q i)) ∧ h 0 ≠ hStar 0 := by
  extract_lets f S q h hStar
  have hcvx : ConvexOn ℝ (Set.Ici (0 : ℝ)) f := by
    refine ⟨convex_Ici 0, fun x _ y _ u v hu hv huv ↦ max_le
      (add_nonneg (mul_nonneg hu (le_max_left _ _)) (mul_nonneg hv (le_max_left _ _))) ?_⟩
    simp only [smul_eq_mul]
    have habs : |u * x + v * y - 1| ≤ u * |x - 1| + v * |y - 1| := by
      have hsub : u * x + v * y - 1 = u * (x - 1) + v * (y - 1) := by linear_combination huv
      rw [hsub]; refine (abs_add_le _ _).trans_eq ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg hv]
    nlinarith [le_max_right (0 : ℝ) (|x - 1| - 1 / 2), le_max_right (0 : ℝ) (|y - 1| - 1 / 2)]
  have hqsum : ∑ i ∈ S, q i = 1 := by
    rw [Fin.sum_univ_two]; norm_num [q]
  have hhsum : ∑ i ∈ S, h i = 3 / 4 := by
    rw [Fin.sum_univ_two]; norm_num [h]
  have hobj_h : ∑ i ∈ S, q i * f (h i / q i) = 0 := by
    rw [Fin.sum_univ_two]; dsimp [f, q, h]
    norm_num [abs_of_nonpos]
  have hobj_star : ∑ i ∈ S, q i * f (hStar i / q i) = 0 := by
    rw [Fin.sum_univ_two]; dsimp [f, q, hStar]; rw [hqsum]
    norm_num [abs_of_nonpos]
  refine ⟨hcvx, by simp [f], fun _ _ ↦ by norm_num [q], by rw [hqsum]; norm_num,
    fun i _ ↦ by fin_cases i <;> norm_num [h], hhsum, hobj_h.trans hobj_star.symm, ?_⟩
  dsimp [h, hStar, q]; rw [hqsum]; norm_num

end Counterexamples

end Papers.arxiv_2604_04987
