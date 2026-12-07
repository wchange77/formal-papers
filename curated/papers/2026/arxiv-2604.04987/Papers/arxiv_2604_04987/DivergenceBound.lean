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
public import Papers.arxiv_2604_04987.SpeculativeSampling
public import Papers.arxiv_2604_04987.ConstrainedOptimization

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Controlled Overall Divergence Bound for Constrained Speculative Sampling

Formalizes Theorem 3 and its appendix proof from
Yongchang Hao and Lili Mou, *Cactus: Accelerating Auto-Regressive Decoding with Constrained
Acceptance Speculative Sampling* (`arXiv:2604.04987v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2604_04987.algCondOut`, `Papers.arxiv_2604_04987.algOverallDist`: conditional
  output distribution given a drafted token and overall single-step algorithm distribution.
* `Papers.arxiv_2604_04987.algOverallDist_between_of_propDist`,
  `Papers.arxiv_2604_04987.pmfFDiv_algOverallDist_propDist_le`,
  `Papers.arxiv_2604_04987.pmfFDiv_algOverallDist_optGamma_le`: pointwise betweenness
  of the overall distribution for proportional target families and domination by $D_f(p \Vert q)$.
* `Papers.arxiv_2604_04987.feasibleFamilies`, `Papers.arxiv_2604_04987.gammaBound`,
  `Papers.arxiv_2604_04987.monotoneOn_gammaBound`,
  `Papers.arxiv_2604_04987.continuousOn_gammaBound`,
  `Papers.arxiv_2604_04987.gammaBound_zero_eq_zero`: worst-case divergence envelope $\Gamma$,
  monotonicity, continuity on $[0, \infty)$, and vanishing at $\delta = 0$ under a strict
  supporting line at $1$.
* `Papers.arxiv_2604_04987.hbound_theorem`, `Papers.arxiv_2604_04987.hbound_theorem_kl`:
  packaged divergence bound for general $f$-divergences and specialization to KL divergence.
* `Papers.arxiv_2604_04987.hbound_fin_three_witness`,
  `Papers.arxiv_2604_04987.theorem3_gamma_zero_flat_counterexample`: non-degenerate
  $\mathrm{Fin}\,3$ KL non-vacuity witness and sharpness counterexample when $f$ lacks a strict
  supporting line at $1$.

## Source correspondence

Corresponds to `content.tex` (`arXiv:2604.04987v1`):
`\label{thm:hbound}` and Appendix `\label{apx:prf:hbound}`.

## Formalization Notes

In `\label{apx:prf:hbound}`, two properties require additional qualification beyond bare
convexity of $f$: (1) $\Gamma(0) = 0$ requires $D_f(h_n \Vert q) \le 0 \implies h_n = q$
(guaranteed by `InformationTheory.HasStrictSupportingLineAtOne f`, and failing for flat-bottom
convex generators such as $f(t) = \max\{0, |t - 1| - 1/2\}$, as witnessed by
`theorem3_gamma_zero_flat_counterexample`); (2) $D_f(h_{\mathrm{alg}} \Vert q) \le D_f(p \Vert q)$
holds for proportional families `fun n ↦ propDist q n (γ n)` with $q(n) \le \gamma_n \le 1$,
though arbitrary families in $\mathcal{H}_0$ under flat-bottom $f$ can violate it.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2604_04987

/-! ### Conditional and overall algorithm distribution -/

section OverallDistribution

/-- Conditional output distribution when token `n` is drafted under draft distribution `p` and
target family `h : V → PMF V`: accepts `n` with probability `specAcceptRate p (h n) n`, or
resamples from `specRecoverDist p (h n)`. -/
noncomputable def algCondOut {V : Type*} [Fintype V] (p : PMF V) (h : V → PMF V) (n : V) :
    PMF V :=
  (PMF.pure n).mix
    (a := Real.toNNReal (specAcceptRate p (h n) n))
    (b := Real.toNNReal (1 - specAcceptRate p (h n) n))
    (NNReal.coe_injective (by
      rw [NNReal.coe_add, NNReal.coe_one,
        Real.coe_toNNReal _ (specAcceptRate_nonneg _ _ _),
        Real.coe_toNNReal _ (sub_nonneg.mpr (specAcceptRate_le_one _ _ _))]
      ring))
    (specRecoverDist p (h n))

/-- Definitional unfolding of `algCondOut`. -/
theorem algCondOut_def {V : Type*} [Fintype V] (p : PMF V) (h : V → PMF V) (n : V) :
    algCondOut p h n =
      (PMF.pure n).mix
        (a := Real.toNNReal (specAcceptRate p (h n) n))
        (b := Real.toNNReal (1 - specAcceptRate p (h n) n))
        (NNReal.coe_injective (by
          rw [NNReal.coe_add, NNReal.coe_one,
            Real.coe_toNNReal _ (specAcceptRate_nonneg _ _ _),
            Real.coe_toNNReal _ (sub_nonneg.mpr (specAcceptRate_le_one _ _ _))]
          ring))
        (specRecoverDist p (h n)) := rfl

/-- Pointwise evaluation in `ℝ` of `algCondOut p h n`. -/
theorem algCondOut_apply_toReal {V : Type*} [Fintype V] [DecidableEq V]
    (p : PMF V) (h : V → PMF V) (n i : V) :
    (algCondOut p h n i).toReal =
      (if i = n then specAcceptRate p (h n) n else 0) +
        (1 - specAcceptRate p (h n) n) * (specRecoverDist p (h n) i).toReal := by
  rw [algCondOut_def, PMF.mix_apply]
  have h1 : (Real.toNNReal (specAcceptRate p (h n) n) : ℝ≥0∞) * PMF.pure n i ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top ((PMF.pure n).apply_ne_top i)
  have h2 : (Real.toNNReal (1 - specAcceptRate p (h n) n) : ℝ≥0∞) *
      specRecoverDist p (h n) i ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top ((specRecoverDist p (h n)).apply_ne_top i)
  rw [ENNReal.toReal_add h1 h2, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.coe_toReal, ENNReal.coe_toReal,
    Real.coe_toNNReal _ (specAcceptRate_nonneg _ _ _),
    Real.coe_toNNReal _ (sub_nonneg.mpr (specAcceptRate_le_one _ _ _)), PMF.pure_apply]
  by_cases hi : i = n
  · subst hi; simp
  · simp [hi]

/-- Overall single-step distribution induced by drafting `n ~ p` and returning
`algCondOut p h n`. -/
noncomputable def algOverallDist {V : Type*} [Fintype V] (p : PMF V) (h : V → PMF V) : PMF V :=
  p.bind (algCondOut p h)

/-- Definitional unfolding of `algOverallDist`. -/
theorem algOverallDist_def {V : Type*} [Fintype V] (p : PMF V) (h : V → PMF V) :
    algOverallDist p h = p.bind (algCondOut p h) := rfl

/-- Pointwise evaluation in `ℝ` of `algOverallDist p h`. -/
theorem algOverallDist_apply_toReal {V : Type*} [Fintype V] [DecidableEq V]
    (p : PMF V) (h : V → PMF V) (i : V) :
    (algOverallDist p h i).toReal =
      ∑ n : V, (p n).toReal *
        ((if i = n then specAcceptRate p (h n) n else 0) +
          (1 - specAcceptRate p (h n) n) * (specRecoverDist p (h n) i).toReal) := by
  rw [algOverallDist_def, PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum fun n _ ↦ ENNReal.mul_ne_top (p.apply_ne_top n)
      ((algCondOut p h n).apply_ne_top i)]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [ENNReal.toReal_mul, algCondOut_apply_toReal]

/-- For a constant target family `fun _ ↦ q`, `algOverallDist p (fun _ ↦ q)` equals `q`. -/
theorem algOverallDist_const {V : Type*} [Fintype V] (p q : PMF V) :
    algOverallDist p (fun _ ↦ q) = q := by
  classical
  ext i
  apply (ENNReal.toReal_eq_toReal_iff' ((algOverallDist p _).apply_ne_top i)
    (q.apply_ne_top i)).mp
  rw [algOverallDist_apply_toReal]
  have hsum : ∑ n : V, (p n).toReal *
      ((if i = n then specAcceptRate p q n else 0) +
        (1 - specAcceptRate p q n) * (specRecoverDist p q i).toReal) =
      (p i).toReal * specAcceptRate p q i +
        expectedRejectRate p (specAcceptRate p q) * (specRecoverDist p q i).toReal := by
    simp only [mul_add, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_eq_single i]
      · simp
      · intro n _ hni; simp [hni.symm]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · rw [expectedRejectRate_def, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ ↦ by ring
  rw [hsum, ← specOneStep_apply p (specAcceptRate p q) (specAcceptRate_nonneg p q)
    (specAcceptRate_le_one p q) (specRecoverDist p q) i, specOneStep_eq_target]

/-- Support preservation: if every `h n` has support contained in `q.support`, then so does
`algOverallDist p h`. -/
theorem algOverallDist_support_subset {V : Type*} [Fintype V] {p q : PMF V} {h : V → PMF V}
    (hsub : ∀ n, (h n).support ⊆ q.support) :
    (algOverallDist p h).support ⊆ q.support := by
  classical
  intro i hi
  by_contra hqi
  have hq0 : q i = 0 := (q.apply_eq_zero_iff i).mpr hqi
  have hzero : ∀ n : V, (p n).toReal *
      ((if i = n then specAcceptRate p (h n) n else 0) +
        (1 - specAcceptRate p (h n) n) * (specRecoverDist p (h n) i).toReal) = 0 := by
    intro n
    have hhi : (h n i).toReal = 0 := by
      have : h n i = 0 := (h n |>.apply_eq_zero_iff i).mpr fun hm ↦ hqi (hsub n hm)
      simp [this]
    by_cases hin : i = n
    · subst hin
      have hmin : (p i).toReal * specAcceptRate p (h i) i = 0 := by
        rw [mul_specAcceptRate_eq_min, hhi, min_eq_right ENNReal.toReal_nonneg]
      have hrec : (1 - specAcceptRate p (h i) i) * (specRecoverDist p (h i) i).toReal = 0 := by
        by_cases hpi : p i = 0
        · simp [specAcceptRate_apply_of_zero _ _ hpi]
        · have hp_pos := ENNReal.toReal_pos hpi (p.apply_ne_top i)
          rw [specAcceptRate_apply_of_ne_zero _ _ hpi, hhi, zero_div, min_eq_left zero_le_one,
            sub_zero, one_mul]
          by_cases hpeq : p = h i
          · rw [← hpeq] at hhi; linarith
          · rw [specRecoverDist_apply_of_ne hpeq i, hhi, zero_sub, mul_specAcceptRate_eq_min, hhi,
              min_eq_right ENNReal.toReal_nonneg, neg_zero, zero_div]
      rw [ite_eq_left rfl]; linear_combination hmin + (p i).toReal * hrec
    · have hrec : (1 - specAcceptRate p (h n) n) * (specRecoverDist p (h n) i).toReal = 0 := by
        by_cases hpeq : p = h n
        · simp [← hpeq]
        · rw [specRecoverDist_apply_of_ne hpeq i, mul_specAcceptRate_eq_min, hhi,
            min_eq_right ENNReal.toReal_nonneg, sub_self, zero_div, mul_zero]
      rw [ite_eq_right hin, zero_add, hrec, mul_zero]
  have hsum : (algOverallDist p h i).toReal = 0 := by
    rw [algOverallDist_apply_toReal]; exact Finset.sum_eq_zero fun n _ ↦ hzero n
  have hai0 : algOverallDist p h i = 0 :=
    ((ENNReal.toReal_eq_zero_iff _).mp hsum).resolve_right
      ((algOverallDist p h).apply_ne_top i)
  exact ((algOverallDist p h).mem_support_iff i).mp hi hai0

end OverallDistribution

/-! ### Pointwise betweenness and `D_f(h_alg ‖ q) ≤ D_f(p ‖ q)` -/

section PointwiseBetweenness

private lemma pmf_eq_pure_of_toReal_eq_one {V : Type*} [Finite V] {q : PMF V} {n : V}
    (hqn : (q n).toReal = 1) : q = PMF.pure n := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have htot := q.sum_toReal_eq_one
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ n), hqn] at htot
  have hzero : ∀ i ∈ Finset.univ.erase n, (q i).toReal = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ ENNReal.toReal_nonneg).mp (by linarith)
  ext i; by_cases hi : i = n
  · subst hi; rw [PMF.pure_apply, ite_eq_left rfl, ← ENNReal.ofReal_toReal (q.apply_ne_top i),
      hqn, ENNReal.ofReal_one]
  · rw [PMF.pure_apply, ite_eq_right hi, ← ENNReal.ofReal_toReal (q.apply_ne_top i),
      hzero i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩), ENNReal.ofReal_zero]

private lemma propDist_toReal_self_of_le_one {V : Type*} [Fintype V] [DecidableEq V]
    {q : PMF V} {n : V} {γ : ℝ} (hqγ : (q n).toReal ≤ γ) (hγ1 : γ ≤ 1) :
    (propDist q n γ n).toReal = γ := by
  have hγ0 : 0 ≤ γ := ENNReal.toReal_nonneg.trans hqγ
  rcases lt_or_eq_of_le (q.isProbDist_toProbDist.le_one n) with hq1 | hq1
  · exact propDist_toReal_self hγ0 hγ1 hq1
  · have hγ_eq : γ = 1 := le_antisymm hγ1 (hq1 ▸ hqγ)
    subst hγ_eq; simp

private lemma propDist_toReal_ne_le {V : Type*} [Fintype V] [DecidableEq V]
    {q : PMF V} {n i : V} {γ : ℝ} (hqγ : (q n).toReal ≤ γ) (hγ1 : γ ≤ 1) (hi : i ≠ n) :
    (propDist q n γ i).toReal ≤ (q i).toReal := by
  have hγ0 : 0 ≤ γ := ENNReal.toReal_nonneg.trans hqγ
  rcases lt_or_eq_of_le (q.isProbDist_toProbDist.le_one n) with hq1 | hq1
  · rw [propDist_toReal_ne hγ0 hγ1 hq1 hi]
    have hden : 0 < 1 - (q n).toReal := sub_pos.mpr hq1
    have hrat : (1 - γ) / (1 - (q n).toReal) ≤ 1 := (div_le_one hden).mpr (by linarith)
    simpa using mul_le_mul_of_nonneg_right hrat (ENNReal.toReal_nonneg (a := q i))
  · have hγ_eq : γ = 1 := le_antisymm hγ1 (hq1 ▸ hqγ)
    rw [hγ_eq, propDist_one, PMF.pure_apply, ite_eq_right hi, ENNReal.toReal_zero]
    exact ENNReal.toReal_nonneg

private lemma algCondOut_self_propDist {V : Type*} [Fintype V] [DecidableEq V]
    (p q : PMF V) (γ : V → ℝ) (hγ : ∀ n, (q n).toReal ≤ γ n ∧ γ n ≤ 1) (i : V) :
    let h := fun n ↦ propDist q n (γ n)
    (p i).toReal * (algCondOut p h i i).toReal = min (p i).toReal (γ i) := by
  intro h
  rw [algCondOut_apply_toReal, ite_eq_left rfl]
  have hi_eq : (h i i).toReal = γ i := propDist_toReal_self_of_le_one (hγ i).1 (hγ i).2
  rcases le_or_gt (p i).toReal (γ i) with hle | hlt
  · by_cases hpi : p i = 0
    · simp only [hpi, ENNReal.toReal_zero, zero_mul]
      exact (min_eq_left (ENNReal.toReal_nonneg.trans (hγ i).1)).symm
    · have hp_pos : 0 < (p i).toReal := ENNReal.toReal_pos hpi (p.apply_ne_top i)
      have hacc : specAcceptRate p (h i) i = 1 := by
        rw [specAcceptRate_apply_of_ne_zero _ _ hpi, hi_eq,
          min_eq_right ((one_le_div hp_pos).mpr hle)]
      rw [hacc, sub_self, zero_mul, add_zero, mul_one, min_eq_left hle]
  · have hpi : p i ≠ 0 := fun h0 ↦ by
      rw [h0, ENNReal.toReal_zero] at hlt
      linarith [ENNReal.toReal_nonneg (a := q i), (hγ i).1]
    have hpne : p ≠ h i := fun heq ↦ by
      have := congrArg (fun r : PMF V ↦ (r i).toReal) heq
      rw [hi_eq] at this; linarith
    have hrec : (specRecoverDist p (h i) i).toReal = 0 := by
      rw [specRecoverDist_apply_of_ne hpne i, mul_specAcceptRate_eq_min, hi_eq,
        min_eq_right hlt.le, sub_self, zero_div]
    rw [hrec, mul_zero, add_zero, mul_specAcceptRate_eq_min, hi_eq]

private lemma algCondOut_ne_propDist {V : Type*} [Fintype V] [DecidableEq V]
    (p q : PMF V) (γ : V → ℝ) (hγ : ∀ n, (q n).toReal ≤ γ n ∧ γ n ≤ 1) {n i : V}
    (hne : i ≠ n) :
    let h := fun n ↦ propDist q n (γ n)
    ((p n).toReal ≤ γ n → (p n).toReal * (algCondOut p h n i).toReal = 0) ∧
    (γ n < (p n).toReal → (p n).toReal * (algCondOut p h n i).toReal =
      ((p n).toReal - γ n) / expectedRejectRate p (specAcceptRate p (h n)) *
        max ((h n i).toReal - (p i).toReal) 0) := by
  intro h
  rw [algCondOut_apply_toReal, ite_eq_right hne, zero_add]
  have hn_eq : (h n n).toReal = γ n := propDist_toReal_self_of_le_one (hγ n).1 (hγ n).2
  constructor
  · intro hle
    by_cases hpn : p n = 0
    · simp [hpn]
    · have hp_pos := ENNReal.toReal_pos hpn (p.apply_ne_top n)
      have hacc : specAcceptRate p (h n) n = 1 := by
        rw [specAcceptRate_apply_of_ne_zero _ _ hpn, hn_eq,
          min_eq_right ((one_le_div hp_pos).mpr hle)]
      simp [hacc]
  · intro hlt
    have hpne : p ≠ h n := fun heq ↦ by
      have := congrArg (fun r : PMF V ↦ (r n).toReal) heq
      rw [hn_eq] at this; linarith
    have hmul1 : (p n).toReal * (1 - specAcceptRate p (h n) n) = (p n).toReal - γ n := by
      rw [mul_sub, mul_one, mul_specAcceptRate_eq_min, hn_eq, min_eq_right hlt.le]
    have hrec : (specRecoverDist p (h n) i).toReal =
        max ((h n i).toReal - (p i).toReal) 0 /
          expectedRejectRate p (specAcceptRate p (h n)) := by
      rw [specRecoverDist_apply_of_ne hpne i, mul_specAcceptRate_eq_min]
      congr 1
      rcases le_total ((h n i).toReal) ((p i).toReal) with hle | hge
      · rw [min_eq_right hle, sub_self, max_eq_right (sub_nonpos.mpr hle)]
      · rw [min_eq_left hge, max_eq_left (sub_nonneg.mpr hge)]
    rw [← mul_assoc, hmul1, hrec]; ring

/-- **Pointwise betweenness of `algOverallDist`**: for any family `h n = propDist q n (γ n)` with
`(q n).toReal ≤ γ n ≤ 1`, every coordinate of `algOverallDist p h` lies pointwise between `p` and
`q`. -/
theorem algOverallDist_between_of_propDist {V : Type*} [Fintype V] [DecidableEq V]
    (p q : PMF V) (γ : V → ℝ) (hγ : ∀ n, (q n).toReal ≤ γ n ∧ γ n ≤ 1) (i : V) :
    let h := fun n ↦ propDist q n (γ n)
    min (p i).toReal (q i).toReal ≤ (algOverallDist p h i).toReal ∧
      (algOverallDist p h i).toReal ≤ max (p i).toReal (q i).toReal := by
  intro h
  have hsum : (algOverallDist p h i).toReal =
      ∑ n : V, (p n).toReal * (algCondOut p h n i).toReal := by
    rw [algOverallDist_apply_toReal]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [algCondOut_apply_toReal]
  have hsplit : (algOverallDist p h i).toReal =
      (p i).toReal * (algCondOut p h i i).toReal +
        ∑ n ∈ Finset.univ.erase i, (p n).toReal * (algCondOut p h n i).toReal := by
    rw [hsum, ← Finset.add_sum_erase Finset.univ
      (fun n ↦ (p n).toReal * (algCondOut p h n i).toReal) (Finset.mem_univ i)]
  have hself := algCondOut_self_propDist p q γ hγ i
  rcases le_or_gt (q i).toReal (p i).toReal with hqp | hpq
  · rw [min_eq_right hqp, max_eq_left hqp]
    have hzero : ∀ n ∈ Finset.univ.erase i, (p n).toReal * (algCondOut p h n i).toReal = 0 := by
      intro n hn
      have hne := (Finset.ne_of_mem_erase hn).symm
      rcases le_or_gt (p n).toReal (γ n) with hle | hlt
      · exact (algCondOut_ne_propDist p q γ hγ hne).1 hle
      · rw [(algCondOut_ne_propDist p q γ hγ hne).2 hlt]
        have hni_le : (h n i).toReal ≤ (p i).toReal :=
          (propDist_toReal_ne_le (hγ n).1 (hγ n).2 hne).trans hqp
        rw [max_eq_right (sub_nonpos.mpr hni_le), mul_zero]
    rw [hsplit, hself, Finset.sum_eq_zero hzero, add_zero]
    exact ⟨le_min hqp (hγ i).1, min_le_left _ _⟩
  · rw [min_eq_left hpq.le, max_eq_right hpq.le]
    have hnn : ∀ n ∈ Finset.univ.erase i, 0 ≤ (p n).toReal * (algCondOut p h n i).toReal :=
      fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    have hself_eq : (p i).toReal * (algCondOut p h i i).toReal = (p i).toReal := by
      rw [hself]; exact min_eq_left (hpq.le.trans (hγ i).1)
    refine ⟨?_, ?_⟩
    · rw [hsplit, hself_eq]
      exact le_add_of_nonneg_right (Finset.sum_nonneg hnn)
    · set S : Finset V := Finset.univ.filter fun n ↦ γ n < (p n).toReal
      have hiS : i ∉ S := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
        exact hpq.le.trans (hγ i).1
      have hrest : ∑ n ∈ Finset.univ.erase i, (p n).toReal * (algCondOut p h n i).toReal =
          ∑ n ∈ S, (p n).toReal * (algCondOut p h n i).toReal := by
        rw [← Finset.sum_sdiff (Finset.subset_iff.mpr fun n hn ↦
          Finset.mem_erase.mpr ⟨fun heq ↦ by subst heq; exact hiS hn, Finset.mem_univ n⟩)]
        have hzero_diff : ∑ n ∈ Finset.univ.erase i \ S,
            (p n).toReal * (algCondOut p h n i).toReal = 0 := by
          refine Finset.sum_eq_zero fun n hn ↦ ?_
          rw [Finset.mem_sdiff] at hn
          have hne := (Finset.ne_of_mem_erase hn.1).symm
          have hle : (p n).toReal ≤ γ n := by
            by_contra! hlt
            exact hn.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ n, hlt⟩)
          exact (algCondOut_ne_propDist p q γ hγ hne).1 hle
        rw [hzero_diff, zero_add]
      rw [hsplit, hself_eq, hrest]
      rcases S.eq_empty_or_nonempty with hS_empty | hS_ne
      · rw [hS_empty, Finset.sum_empty, add_zero]; exact hpq.le
      · set W : ℝ := ∑ j ∈ S, ((p j).toReal - γ j)
        have hW_pos : 0 < W := Finset.sum_pos (fun j hj ↦
          sub_pos.mpr (Finset.mem_filter.mp hj).2) hS_ne
        have hterm_le : ∀ n ∈ S, (p n).toReal * (algCondOut p h n i).toReal ≤
            ((p n).toReal - γ n) / W * ((q i).toReal - (p i).toReal) := by
          intro n hn
          have hne : i ≠ n := fun heq ↦ by subst heq; exact hiS hn
          have hn_lt : γ n < (p n).toReal := (Finset.mem_filter.mp hn).2
          rw [(algCondOut_ne_propDist p q γ hγ hne).2 hn_lt]
          have hrej_ge : W ≤ expectedRejectRate p (specAcceptRate p (h n)) := by
            rw [expectedRejectRate_specAcceptRate_eq_sum_sub_min]
            refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
              fun j _ _ ↦ sub_nonneg.mpr (min_le_left _ _))
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hj_lt : γ j < (p j).toReal := (Finset.mem_filter.mp hj).2
            have hj_le : (h n j).toReal ≤ γ j := by
              by_cases hjn : j = n
              · subst hjn; rw [propDist_toReal_self_of_le_one (hγ j).1 (hγ j).2]
              · exact (propDist_toReal_ne_le (hγ n).1 (hγ n).2 hjn).trans (hγ j).1
            exact sub_le_sub_left (min_le_of_right_le hj_le) _
          have hdiv_le : ((p n).toReal - γ n) / expectedRejectRate p (specAcceptRate p (h n)) ≤
              ((p n).toReal - γ n) / W :=
            div_le_div_of_nonneg_left (sub_nonneg.mpr hn_lt.le) hW_pos hrej_ge
          have hmax_le : max ((h n i).toReal - (p i).toReal) 0 ≤ (q i).toReal - (p i).toReal :=
            max_le (sub_le_sub_right (propDist_toReal_ne_le (hγ n).1 (hγ n).2 hne) _)
              (sub_nonneg.mpr hpq.le)
          exact mul_le_mul hdiv_le hmax_le (le_max_right _ _)
            (div_nonneg (sub_nonneg.mpr hn_lt.le) hW_pos.le)
        have hsum_S : ∑ n ∈ S, (p n).toReal * (algCondOut p h n i).toReal ≤
            (q i).toReal - (p i).toReal := by
          calc ∑ n ∈ S, (p n).toReal * (algCondOut p h n i).toReal
              ≤ ∑ n ∈ S, ((p n).toReal - γ n) / W * ((q i).toReal - (p i).toReal) :=
                Finset.sum_le_sum hterm_le
            _ = (W / W) * ((q i).toReal - (p i).toReal) := by
                rw [← Finset.sum_mul, ← Finset.sum_div]
            _ = (q i).toReal - (p i).toReal := by rw [div_self hW_pos.ne', one_mul]
        linarith

/-- Divergence bound by the draft divergence `pmfFDiv f p q` for any proportional target family
`fun n ↦ propDist q n (γ n)` with `(q n).toReal ≤ γ n ≤ 1`. -/
theorem pmfFDiv_algOverallDist_propDist_le {V : Type*} [Fintype V] [DecidableEq V]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (p q : PMF V) (γ : V → ℝ) (hγ : ∀ n, (q n).toReal ≤ γ n ∧ γ n ≤ 1) :
    InformationTheory.pmfFDiv f (algOverallDist p (fun n ↦ propDist q n (γ n))) q ≤
      InformationTheory.pmfFDiv f p q :=
  InformationTheory.pmfFDiv_le_of_between hf hf1 (algOverallDist_between_of_propDist p q γ hγ)

/-- Divergence bound by `pmfFDiv f p q` for the constrained-optimal family
`fun n ↦ propDist q n (optGamma q f δ n)`. -/
theorem pmfFDiv_algOverallDist_optGamma_le {V : Type*} [Fintype V] [DecidableEq V]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (p q : PMF V) (δ : ℝ) :
    InformationTheory.pmfFDiv f
        (algOverallDist p (fun n ↦ propDist q n (optGamma q f δ n))) q ≤
      InformationTheory.pmfFDiv f p q :=
  pmfFDiv_algOverallDist_propDist_le hf hf1 p q (optGamma q f δ)
    fun n ↦ optGamma_mem_Icc hf1 q δ n

end PointwiseBetweenness

/-! ### Feasible families and properties of `gammaBound` -/

section GammaBound

/-- Set of target families `h : V → PMF V` that are $f$-divergence feasible with budget `δ` at
every drafted token `n`. -/
def feasibleFamilies {V : Type*} (q : PMF V) (f : ℝ → ℝ) (δ : ℝ) : Set (V → PMF V) :=
  {h | ∀ n, IsFeasibleDiv q f δ (h n)}

/-- Definitional unfolding of `feasibleFamilies`. -/
theorem feasibleFamilies_def {V : Type*} (q : PMF V) (f : ℝ → ℝ) (δ : ℝ) :
    feasibleFamilies q f δ = {h | ∀ n, IsFeasibleDiv q f δ (h n)} := rfl

/-- Characterization of membership in `feasibleFamilies`. -/
@[simp, grind =]
theorem mem_feasibleFamilies_iff {V : Type*} (q : PMF V) (f : ℝ → ℝ) (δ : ℝ) (h : V → PMF V) :
    h ∈ feasibleFamilies q f δ ↔ ∀ n, IsFeasibleDiv q f δ (h n) := Iff.rfl

/-- Worst-case divergence envelope $\Gamma(\delta) = \sup_{h \in \mathcal{H}_\delta}
D_f(h_{\mathrm{alg}} \Vert q)$ over all feasible target families. -/
noncomputable def gammaBound {V : Type*} [Fintype V] (f : ℝ → ℝ) (p q : PMF V) (δ : ℝ) :
    ℝ≥0∞ :=
  ⨆ h ∈ feasibleFamilies q f δ, InformationTheory.pmfFDiv f (algOverallDist p h) q

/-- Definitional unfolding of `gammaBound`. -/
theorem gammaBound_def {V : Type*} [Fintype V] (f : ℝ → ℝ) (p q : PMF V) (δ : ℝ) :
    gammaBound f p q δ =
      ⨆ h ∈ feasibleFamilies q f δ, InformationTheory.pmfFDiv f (algOverallDist p h) q := rfl

/-- Any feasible target family has overall divergence at most `gammaBound f p q δ`. -/
theorem pmfFDiv_algOverallDist_le_gammaBound {V : Type*} [Fintype V] (f : ℝ → ℝ)
    (p q : PMF V) {δ : ℝ} {h : V → PMF V} (hh : h ∈ feasibleFamilies q f δ) :
    InformationTheory.pmfFDiv f (algOverallDist p h) q ≤ gammaBound f p q δ :=
  le_iSup₂ (f := fun h _ ↦ InformationTheory.pmfFDiv f (algOverallDist p h) q) h hh

/-- Combined overall divergence bound for the constrained-optimal family
`fun n ↦ propDist q n (optGamma q f δ n)`. -/
theorem pmfFDiv_algOverallDist_optGamma_le_min {V : Type*} [Fintype V] [DecidableEq V]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) (p q : PMF V) (δ : ℝ) :
    InformationTheory.pmfFDiv f
        (algOverallDist p (fun n ↦ propDist q n (optGamma q f δ n))) q ≤
      min (gammaBound f p q δ) (InformationTheory.pmfFDiv f p q) :=
  le_min
    (pmfFDiv_algOverallDist_le_gammaBound f p q fun n ↦ pmfFDiv_propDist_optGamma_le hf hf1 q δ n)
    (pmfFDiv_algOverallDist_optGamma_le hf hf1 p q δ)

/-- Global monotonicity of `gammaBound f p q` on `ℝ`. -/
theorem monotone_gammaBound {V : Type*} [Fintype V] (f : ℝ → ℝ) (p q : PMF V) :
    Monotone (gammaBound f p q) := by
  intro δ₁ δ₂ hle
  refine iSup₂_le fun h hh ↦ pmfFDiv_algOverallDist_le_gammaBound f p q fun n ↦ ?_
  exact (hh n).trans (ENNReal.ofReal_le_ofReal hle)

/-- Monotonicity of `gammaBound f p q` on `[0, ∞)`. -/
theorem monotoneOn_gammaBound {V : Type*} [Fintype V] (f : ℝ → ℝ) (p q : PMF V) :
    MonotoneOn (gammaBound f p q) (Set.Ici (0 : ℝ)) :=
  (monotone_gammaBound f p q).monotoneOn _

private noncomputable def acceptRateReal {V : Type*} (p : PMF V) (h : V → ℝ) (n : V) : ℝ :=
  if p n = 0 then 1 else min (h n / (p n).toReal) 1

private lemma acceptRateReal_eq {V : Type*} [Fintype V] (p : PMF V) {h : V → ℝ}
    (hp : ProbabilityTheory.IsProbDist h) (n : V) :
    acceptRateReal p h n = specAcceptRate p hp.toPMF n := by
  rw [acceptRateReal, specAcceptRate_def, hp.toReal_toPMF_apply]

private lemma continuous_acceptRateReal {V : Type*} (p : PMF V) (n : V) :
    Continuous (fun h : V → ℝ ↦ acceptRateReal p h n) := by
  by_cases hpn : p n = 0
  · simp [acceptRateReal, hpn, continuous_const]
  · simp only [acceptRateReal, ite_eq_right hpn]
    exact ((continuous_apply n).div_const _).min continuous_const

private noncomputable def rejectRateReal {V : Type*} [Fintype V] (p : PMF V) (h : V → ℝ) : ℝ :=
  ∑ x : V, (p x).toReal * (1 - acceptRateReal p h x)

private lemma rejectRateReal_eq {V : Type*} [Fintype V] (p : PMF V) {h : V → ℝ}
    (hp : ProbabilityTheory.IsProbDist h) :
    rejectRateReal p h = expectedRejectRate p (specAcceptRate p hp.toPMF) := by
  rw [rejectRateReal, expectedRejectRate_def]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [acceptRateReal_eq p hp x]

private lemma continuous_rejectRateReal {V : Type*} [Fintype V] (p : PMF V) :
    Continuous (rejectRateReal p) :=
  continuous_finsetSum Finset.univ fun x _ ↦
    continuous_const.mul (continuous_const.sub (continuous_acceptRateReal p x))

private noncomputable def condOutReal {V : Type*} [Fintype V] [DecidableEq V]
    (p : PMF V) (n : V) (h : V → ℝ) (i : V) : ℝ :=
  (if i = n then acceptRateReal p h n else 0) +
    (1 - acceptRateReal p h n) *
      ((h i - (p i).toReal * acceptRateReal p h i) / rejectRateReal p h)

private lemma condOutReal_eq {V : Type*} [Fintype V] [DecidableEq V]
    (p : PMF V) (n : V) {h : V → ℝ} (hp : ProbabilityTheory.IsProbDist h) (i : V) :
    condOutReal p n h i = (algCondOut p (fun _ ↦ hp.toPMF) n i).toReal := by
  rw [condOutReal, algCondOut_apply_toReal, acceptRateReal_eq p hp n]
  by_cases hpeq : p = hp.toPMF
  · rw [← hpeq, specAcceptRate_self, sub_self, zero_mul, zero_mul]
  · rw [specRecoverDist_apply_of_ne hpeq i, hp.toReal_toPMF_apply, acceptRateReal_eq p hp i,
      rejectRateReal_eq p hp]

private lemma continuousOn_condOutReal {V : Type*} [Fintype V] [DecidableEq V]
    (p : PMF V) (n i : V) :
    ContinuousOn (fun h : V → ℝ ↦ condOutReal p n h i)
      {h : V → ℝ | ProbabilityTheory.IsProbDist h} := by
  intro h₀ hh₀
  by_cases hpeq : p = hh₀.toPMF
  · have hval0 : condOutReal p n h₀ i = if i = n then 1 else 0 := by
      rw [condOutReal_eq p n hh₀ i, algCondOut_apply_toReal, ← hpeq, specAcceptRate_self,
        sub_self, zero_mul, add_zero]
    rw [ContinuousWithinAt, hval0, ← tendsto_sub_nhds_zero_iff]
    refine squeeze_zero_norm' (a := fun h : V → ℝ ↦ 1 - acceptRateReal p h n)
      (eventually_nhdsWithin_of_forall fun h hh ↦ ?_) ?_
    · rw [condOutReal_eq p n hh i, algCondOut_apply_toReal, Real.norm_eq_abs]
      set a := specAcceptRate p hh.toPMF n
      set r := (specRecoverDist p hh.toPMF i).toReal
      have ha1 : 0 ≤ 1 - a := sub_nonneg.mpr (specAcceptRate_le_one _ _ _)
      have hr0 : 0 ≤ r := ENNReal.toReal_nonneg
      have hr1 : r ≤ 1 := (specRecoverDist p hh.toPMF).isProbDist_toProbDist.le_one i
      have hsub : 1 - a = 1 - acceptRateReal p h n := by rw [acceptRateReal_eq p hh n]
      rw [← hsub]
      by_cases hin : i = n
      · rw [ite_eq_left hin, ite_eq_left hin,
          show a + (1 - a) * r - 1 = -((1 - a) * (1 - r)) by ring, abs_neg, abs_mul,
          abs_of_nonneg ha1, abs_of_nonneg (sub_nonneg.mpr hr1)]
        exact mul_le_of_le_one_right ha1 (by linarith)
      · rw [ite_eq_right hin, ite_eq_right hin, zero_add, sub_zero, abs_mul,
          abs_of_nonneg ha1, abs_of_nonneg hr0]
        exact mul_le_of_le_one_right ha1 hr1
    · have hcont : Continuous (fun h : V → ℝ ↦ 1 - acceptRateReal p h n) :=
        continuous_const.sub (continuous_acceptRateReal p n)
      have hz : 1 - acceptRateReal p h₀ n = 0 := by
        rw [acceptRateReal_eq p hh₀ n, ← hpeq, specAcceptRate_self, sub_self]
      simpa [hz] using (hcont.continuousAt (x := h₀)).tendsto.mono_left nhdsWithin_le_nhds
  · have hrej_ne : rejectRateReal p h₀ ≠ 0 := by
      rw [rejectRateReal_eq p hh₀]
      exact ((expectedRejectRate_specAcceptRate_pos_iff p hh₀.toPMF).mpr hpeq).ne'
    have hcont1 : Continuous (fun h : V → ℝ ↦ if i = n then acceptRateReal p h n else 0) := by
      by_cases hin : i = n
      · simp [hin, continuous_acceptRateReal p n]
      · simp [hin, continuous_const]
    have hcont_num : Continuous (fun h : V → ℝ ↦ h i - (p i).toReal * acceptRateReal p h i) :=
      (continuous_apply i).sub (continuous_const.mul (continuous_acceptRateReal p i))
    have hcontAt : ContinuousAt (fun h : V → ℝ ↦ condOutReal p n h i) h₀ :=
      (hcont1.continuousAt).add
        ((continuous_const.sub (continuous_acceptRateReal p n)).continuousAt.mul
          (hcont_num.continuousAt.div (continuous_rejectRateReal p).continuousAt hrej_ne))
    exact hcontAt.continuousWithinAt

private noncomputable def algOverallReal {V : Type*} [Fintype V] [DecidableEq V]
    (p : PMF V) (H : V → (V → ℝ)) (i : V) : ℝ :=
  ∑ n : V, (p n).toReal * condOutReal p n (H n) i

private lemma algOverallReal_eq {V : Type*} [Fintype V] [DecidableEq V]
    (p : PMF V) {H : V → (V → ℝ)} (hH : ∀ n, ProbabilityTheory.IsProbDist (H n)) (i : V) :
    algOverallReal p H i = (algOverallDist p (fun n ↦ (hH n).toPMF) i).toReal := by
  rw [algOverallReal, algOverallDist_apply_toReal]
  exact Finset.sum_congr rfl fun n _ ↦ by
    rw [condOutReal_eq p n (hH n) i, algCondOut_apply_toReal]

private lemma continuousOn_algOverallReal {V : Type*} [Fintype V] [DecidableEq V]
    (p : PMF V) :
    ContinuousOn (algOverallReal p)
      {H : V → (V → ℝ) | ∀ n, ProbabilityTheory.IsProbDist (H n)} := by
  rw [continuousOn_pi]; intro i
  refine continuousOn_finsetSum Finset.univ fun n _ ↦ ?_
  refine ContinuousOn.mul continuousOn_const ?_
  exact (continuousOn_condOutReal p n i).comp (continuous_apply n).continuousOn fun _ hH ↦ hH n

private noncomputable def fDivVec {V : Type*} [Fintype V]
    (f : ℝ → ℝ) (q : PMF V) (r : V → ℝ) : ℝ≥0∞ :=
  ∑ x : V, q x * InformationTheory.fDivIntegrand f (r x / (q x).toReal)

private lemma fDivVec_eq_of_pmf {V : Type*} [Fintype V] (f : ℝ → ℝ) {q h : PMF V}
    (hsupp : h.support ⊆ q.support) :
    InformationTheory.pmfFDiv f h q = fDivVec f q h.toProbDist := by
  rw [InformationTheory.pmfFDiv_eq_sum_fDivIntegrand f hsupp, fDivVec]
  rfl

private lemma pmf_support_subset_of_fDiv_ne_top {V : Type*} (f : ℝ → ℝ) {h q : PMF V}
    (hne : InformationTheory.pmfFDiv f h q ≠ ⊤) : h.support ⊆ q.support := by
  by_contra hsub
  exact hne (InformationTheory.pmfFDiv_of_not_support_subset f hsub)

private lemma fDivVec_algOverallReal_eq {V : Type*} [Fintype V] [DecidableEq V]
    (f : ℝ → ℝ) (p q : PMF V) {H : V → (V → ℝ)}
    (hH : ∀ n, ProbabilityTheory.IsProbDist (H n) ∧ ∀ x, q x = 0 → H n x = 0) :
    InformationTheory.pmfFDiv f (algOverallDist p (fun n ↦ (hH n).1.toPMF)) q =
      fDivVec f q (algOverallReal p H) := by
  have hsub : ∀ n, ((hH n).1.toPMF).support ⊆ q.support := fun n x hx ↦ by
    rw [PMF.mem_support_iff, (hH n).1.toPMF_apply, ne_eq, ENNReal.ofReal_eq_zero, not_le] at hx
    rw [PMF.mem_support_iff]; intro hqx; linarith [(hH n).2 x hqx]
  have halg_sub := algOverallDist_support_subset (p := p) hsub
  rw [fDivVec_eq_of_pmf f halg_sub]
  congr 1; ext i; exact (algOverallReal_eq p (fun n ↦ (hH n).1) i).symm

/-- Global continuity of `gammaBound f p q` on `ℝ` when `f` is convex on `(0, ∞)` with
`f 1 = 0`. -/
theorem continuous_gammaBound {V : Type*} [Fintype V] {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) (p q : PMF V) :
    Continuous (gammaBound f p q) := by
  classical
  let Sq : Set (V → ℝ) := {r : V → ℝ | ProbabilityTheory.IsProbDist r ∧ ∀ x, q x = 0 → r x = 0}
  let SqProd : Set (V → (V → ℝ)) := {H : V → (V → ℝ) | ∀ n, H n ∈ Sq}
  have hF_cont : ContinuousOn (fun H : V → (V → ℝ) ↦ fDivVec f q (algOverallReal p H)) SqProd := by
    refine (InformationTheory.continuousOn_pmfFDiv_probDist hf hf1 q).comp
      ((continuousOn_algOverallReal p).mono fun H hH n ↦ (hH n).1) fun H hH ↦ ?_
    have hHprob : ∀ n, ProbabilityTheory.IsProbDist (H n) := fun n ↦ (hH n).1
    have halg_eq : algOverallReal p H =
        (algOverallDist p (fun n ↦ (hHprob n).toPMF)).toProbDist := by
      ext i; exact algOverallReal_eq p hHprob i
    rw [halg_eq]
    refine ⟨(algOverallDist p _).isProbDist_toProbDist, fun x hqx ↦ ?_⟩
    have hsub : ∀ n, ((hHprob n).toPMF).support ⊆ q.support := fun n y hy ↦ by
      rw [PMF.mem_support_iff, (hHprob n).toPMF_apply, ne_eq, ENNReal.ofReal_eq_zero,
        not_le] at hy
      rw [PMF.mem_support_iff]; intro hqy; linarith [(hH n).2 y hqy]
    have hx_not : x ∉ (algOverallDist p (fun n ↦ (hHprob n).toPMF)).support :=
      fun hx ↦ (q.mem_support_iff x).mp (algOverallDist_support_subset hsub hx) hqx
    simp [(algOverallDist p _ |>.apply_eq_zero_iff x).mpr hx_not]
  rw [continuous_iff_continuousAt]
  intro δ₀
  rw [ContinuousAt, tendsto_order]
  constructor
  · intro a ha
    rcases le_or_gt δ₀ 0 with hδ₀ | hδ₀
    · refine Filter.Eventually.of_forall fun δ ↦ ha.trans_le ?_
      refine iSup₂_le fun h hh ↦ pmfFDiv_algOverallDist_le_gammaBound f p q fun n ↦ ?_
      have h0 : ENNReal.ofReal δ₀ = 0 := ENNReal.ofReal_of_nonpos hδ₀
      have hh0 : InformationTheory.pmfFDiv f (h n) q = 0 :=
        le_antisymm (h0 ▸ hh n) zero_le
      exact le_of_eq_of_le hh0 zero_le
    · obtain ⟨hStar, h⟩ := lt_iSup_iff.mp ha
      obtain ⟨hhStar, ha_lt⟩ := lt_iSup_iff.mp h
      have hStar_sub : ∀ n, (hStar n).support ⊆ q.support := fun n ↦
        pmf_support_subset_of_fDiv_ne_top f
          (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hhStar n))
      let HStar : V → (V → ℝ) := fun n ↦ (hStar n).toProbDist
      have hStar_mem : HStar ∈ SqProd := fun n ↦ ⟨(hStar n).isProbDist_toProbDist, fun x hqx ↦ by
        have hx0 : hStar n x = 0 := (hStar n |>.apply_eq_zero_iff x).mpr
          fun hm ↦ (q.mem_support_iff x).mp (hStar_sub n hm) hqx
        simp [HStar, hx0]⟩
      let HMix : ℝ → V → (V → ℝ) := fun θ n x ↦ (1 - θ) * HStar n x + θ * (q x).toReal
      have hMix_tendsto : Tendsto HMix (𝓝 (0 : ℝ)) (𝓝 HStar) := by
        rw [tendsto_pi_nhds]; intro n; rw [tendsto_pi_nhds]; intro x
        have hcont : Continuous (fun θ : ℝ ↦ (1 - θ) * HStar n x + θ * (q x).toReal) := by
          fun_prop
        simpa [HMix] using (hcont.continuousAt (x := 0)).tendsto
      have hMix_maps : ∀ θ ∈ Set.Ioo (0 : ℝ) 1, HMix θ ∈ SqProd := fun θ hθ n ↦ by
        refine ⟨ProbabilityTheory.isProbDist_iff.mpr ⟨fun x ↦ ?_, ?_⟩, fun x hqx ↦ ?_⟩
        · exact add_nonneg (mul_nonneg (sub_nonneg.mpr hθ.2.le) ((hStar_mem n).1.nonneg x))
            (mul_nonneg hθ.1.le ENNReal.toReal_nonneg)
        · simp only [HMix, Finset.sum_add_distrib, ← Finset.mul_sum,
            (hStar_mem n).1.sum_eq_one, PMF.sum_toReal_eq_one, mul_one]; ring
        · simp [HMix, (hStar_mem n).2 x hqx, hqx]
      have hMix_within : Tendsto HMix (𝓝[Set.Ioo (0 : ℝ) 1] 0) (𝓝[SqProd] HStar) :=
        tendsto_nhdsWithin_iff.mpr ⟨hMix_tendsto.mono_left nhdsWithin_le_nhds,
          eventually_nhdsWithin_of_forall hMix_maps⟩
      have hF_eq : fDivVec f q (algOverallReal p HStar) =
          InformationTheory.pmfFDiv f (algOverallDist p hStar) q := by
        have h1 := fDivVec_algOverallReal_eq f p q hStar_mem
        have h2 : (fun n ↦ ((hStar_mem n).1.toPMF)) = hStar := by
          ext n x; exact (hStar n).toPMF_toProbDist ▸ rfl
        rw [h2] at h1; exact h1.symm
      have hF_lim : Tendsto (fun θ : ℝ ↦ fDivVec f q (algOverallReal p (HMix θ)))
          (𝓝[Set.Ioo (0 : ℝ) 1] 0)
          (𝓝 (InformationTheory.pmfFDiv f (algOverallDist p hStar) q)) := by
        rw [← hF_eq]; exact (hF_cont HStar hStar_mem).tendsto.comp hMix_within
      have hIoo_ne : (𝓝[Set.Ioo (0 : ℝ) 1] (0 : ℝ)).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo zero_ne_one]; simp)
      obtain ⟨θ, hθ_lt, hθ_mem⟩ :=
        ((hF_lim.eventually (isOpen_Ioi.mem_nhds ha_lt)).and self_mem_nhdsWithin).exists
      let aθ : ℝ≥0 := Real.toNNReal (1 - θ)
      let bθ : ℝ≥0 := Real.toNNReal θ
      have haθ_coe : (aθ : ℝ) = 1 - θ := Real.coe_toNNReal _ (sub_nonneg.mpr hθ_mem.2.le)
      have hbθ_coe : (bθ : ℝ) = θ := Real.coe_toNNReal _ hθ_mem.1.le
      have habθ : aθ + bθ = 1 :=
        NNReal.coe_injective (by rw [NNReal.coe_add, NNReal.coe_one, haθ_coe, hbθ_coe]; ring)
      let hMixPMF : V → PMF V := fun n ↦ (hStar n).mix habθ q
      have hMixPMF_eq : hMixPMF = fun n ↦ (hMix_maps θ hθ_mem n).1.toPMF := by
        ext n x
        rw [PMF.mix_apply, (hMix_maps θ hθ_mem n).1.toPMF_apply]
        have h1 : (aθ : ℝ≥0∞) * hStar n x = ENNReal.ofReal ((1 - θ) * HStar n x) := by
          dsimp [HStar]
          rw [ENNReal.ofReal_mul (sub_nonneg.mpr hθ_mem.2.le), ← haθ_coe,
            ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_toReal ((hStar n).apply_ne_top x)]
        have h2 : (bθ : ℝ≥0∞) * q x = ENNReal.ofReal (θ * (q x).toReal) := by
          rw [ENNReal.ofReal_mul hθ_mem.1.le, ← hbθ_coe, ENNReal.ofReal_coe_nnreal,
            ENNReal.ofReal_toReal (q.apply_ne_top x)]
        rw [h1, h2, ← ENNReal.ofReal_add
          (mul_nonneg (sub_nonneg.mpr hθ_mem.2.le) ((hStar_mem n).1.nonneg x))
          (mul_nonneg hθ_mem.1.le ENNReal.toReal_nonneg)]
      have hF_mix : InformationTheory.pmfFDiv f (algOverallDist p hMixPMF) q =
          fDivVec f q (algOverallReal p (HMix θ)) := by
        rw [hMixPMF_eq]; exact fDivVec_algOverallReal_eq f p q (hMix_maps θ hθ_mem)
      have hfeas_mix : hMixPMF ∈ feasibleFamilies q f ((1 - θ) * δ₀) := fun n ↦ by
        rw [isFeasibleDiv_iff]
        calc InformationTheory.pmfFDiv f ((hStar n).mix habθ q) q
            ≤ (aθ : ℝ≥0∞) * InformationTheory.pmfFDiv f (hStar n) q +
                (bθ : ℝ≥0∞) * InformationTheory.pmfFDiv f q q :=
              InformationTheory.pmfFDiv_mix_le hf hf1 habθ (hStar n) q q
          _ ≤ (aθ : ℝ≥0∞) * ENNReal.ofReal δ₀ + (bθ : ℝ≥0∞) * 0 := by
              rw [InformationTheory.pmfFDiv_self hf1 q]
              gcongr
              exact hhStar n
          _ = ENNReal.ofReal ((1 - θ) * δ₀) := by
              rw [mul_zero, add_zero, ← ENNReal.ofReal_coe_nnreal, haθ_coe,
                ← ENNReal.ofReal_mul (sub_nonneg.mpr hθ_mem.2.le)]
      have h_at_mix : a < gammaBound f p q ((1 - θ) * δ₀) :=
        (hF_mix ▸ hθ_lt).trans_le (pmfFDiv_algOverallDist_le_gammaBound f p q hfeas_mix)
      have hlt_δ₀ : (1 - θ) * δ₀ < δ₀ := by nlinarith [hθ_mem.1]
      filter_upwards [isOpen_Ioi.mem_nhds hlt_δ₀] with δ hδ
      exact h_at_mix.trans_le (monotone_gammaBound f p q hδ.le)
  · intro b hb
    rcases lt_or_ge δ₀ 0 with hδ₀ | hδ₀
    · filter_upwards [isOpen_Iio.mem_nhds hδ₀] with δ hδ
      have hEq : gammaBound f p q δ = gammaBound f p q δ₀ := by
        simp only [gammaBound_def, feasibleFamilies_def, isFeasibleDiv_def,
          ENNReal.ofReal_of_nonpos hδ.le, ENNReal.ofReal_of_nonpos hδ₀.le]
      exact hEq ▸ hb
    · obtain ⟨c, hc1, hc2⟩ := exists_between hb
      have hex : ∃ k : ℕ, gammaBound f p q (δ₀ + 1 / ((k : ℝ) + 1)) ≤ c := by
        by_contra! hgt
        have hseq : ∀ k : ℕ, ∃ h : V → PMF V,
            h ∈ feasibleFamilies q f (δ₀ + 1 / ((k : ℝ) + 1)) ∧
              c < InformationTheory.pmfFDiv f (algOverallDist p h) q := fun k ↦ by
          obtain ⟨h, hh_h⟩ := lt_iSup_iff.mp (hgt k)
          obtain ⟨hh, hc_lt⟩ := lt_iSup_iff.mp hh_h
          exact ⟨h, hh, hc_lt⟩
        choose hseq hhseq hclt using hseq
        let K : Set (V → ℝ) := {r : V → ℝ | ∃ (hr : ProbabilityTheory.IsProbDist r),
          (∀ x, q x = 0 → r x = 0) ∧
          InformationTheory.pmfFDiv f hr.toPMF q ≤ ENNReal.ofReal (δ₀ + 1)}
        have hK_cpt : IsCompact K :=
          InformationTheory.isCompact_pmfFDiv_sublevel hf hf1 q (ENNReal.ofReal (δ₀ + 1))
        have hKP_cpt : IsCompact (Set.univ.pi fun _ : V ↦ K) :=
          isCompact_univ_pi fun _ ↦ hK_cpt
        let Hseq : ℕ → V → (V → ℝ) := fun k n ↦ (hseq k n).toProbDist
        have hHseq_mem : ∀ k : ℕ, Hseq k ∈ Set.univ.pi fun _ : V ↦ K := fun k n _ ↦ by
          have hk_le : δ₀ + 1 / ((k : ℝ) + 1) ≤ δ₀ + 1 := by
            gcongr; exact div_le_self zero_le_one (by linarith)
          have hle_div : InformationTheory.pmfFDiv f (hseq k n) q ≤ ENNReal.ofReal (δ₀ + 1) :=
            (hhseq k n).trans (ENNReal.ofReal_le_ofReal hk_le)
          have hsub := pmf_support_subset_of_fDiv_ne_top f
            (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle_div)
          refine ⟨(hseq k n).isProbDist_toProbDist, fun x hqx ↦ ?_, ?_⟩
          · have hx0 : hseq k n x = 0 := (hseq k n |>.apply_eq_zero_iff x).mpr
              fun hm ↦ (q.mem_support_iff x).mp (hsub hm) hqx
            simp [Hseq, hx0]
          · simpa [Hseq] using hle_div
        obtain ⟨HStar, hHStar_mem, φ, hφ_mono, hφ_lim⟩ := hKP_cpt.tendsto_subseq hHseq_mem
        have hHStar_prob : ∀ n, ProbabilityTheory.IsProbDist (HStar n) :=
          fun n ↦ (hHStar_mem n (Set.mem_univ n)).1
        have hHStar_supp : ∀ n x, q x = 0 → HStar n x = 0 :=
          fun n ↦ (hHStar_mem n (Set.mem_univ n)).2.1
        have hHStar_Sq : HStar ∈ SqProd := fun n ↦ ⟨hHStar_prob n, hHStar_supp n⟩
        have hHseq_Sq : ∀ k, Hseq k ∈ SqProd := fun k n ↦
          ⟨(hHseq_mem k n (Set.mem_univ n)).1, (hHseq_mem k n (Set.mem_univ n)).2.1⟩
        let hStar : V → PMF V := fun n ↦ (hHStar_prob n).toPMF
        have hStar_feas : hStar ∈ feasibleFamilies q f δ₀ := fun n ↦ by
          rw [isFeasibleDiv_iff]
          have hn_lim : Tendsto (fun k ↦ Hseq (φ k) n) atTop (𝓝[Sq] HStar n) :=
            tendsto_nhdsWithin_iff.mpr
              ⟨((continuous_apply n).continuousAt.tendsto).comp hφ_lim,
               Eventually.of_forall fun k ↦ hHseq_Sq (φ k) n⟩
          have hf_lim : Tendsto (fun k ↦ InformationTheory.pmfFDiv f (hseq (φ k) n) q)
              atTop (𝓝 (InformationTheory.pmfFDiv f (hStar n) q)) := by
            have hcont_n := (InformationTheory.continuousOn_pmfFDiv_probDist hf hf1 q
              (HStar n) (hHStar_Sq n)).tendsto.comp hn_lim
            rw [← InformationTheory.pmfFDiv_toPMF_eq_sum f (hHStar_prob n) (hHStar_supp n)]
              at hcont_n
            refine hcont_n.congr fun k ↦ ?_
            dsimp [Function.comp_def]
            have hk_sub : (hseq (φ k) n).support ⊆ q.support :=
              pmf_support_subset_of_fDiv_ne_top f
                (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hhseq (φ k) n))
            rw [fDivVec_eq_of_pmf f hk_sub, fDivVec]
          have hr_lim : Tendsto (fun k ↦ ENNReal.ofReal (δ₀ + 1 / ((φ k : ℝ) + 1)))
              atTop (𝓝 (ENNReal.ofReal δ₀)) := by
            refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
            have ht0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
              tendsto_one_div_add_atTop_nhds_zero_nat
            simpa using tendsto_const_nhds.add (ht0.comp hφ_mono.tendsto_atTop)
          exact le_of_tendsto_of_tendsto hf_lim hr_lim
            (Eventually.of_forall fun k ↦ hhseq (φ k) n)
        have hF_lim : Tendsto
            (fun k ↦ InformationTheory.pmfFDiv f (algOverallDist p (hseq (φ k))) q)
            atTop (𝓝 (InformationTheory.pmfFDiv f (algOverallDist p hStar) q)) := by
          have hH_within : Tendsto (fun k ↦ Hseq (φ k)) atTop (𝓝[SqProd] HStar) :=
            tendsto_nhdsWithin_iff.mpr ⟨hφ_lim, Eventually.of_forall fun k ↦ hHseq_Sq (φ k)⟩
          have hF_base := (hF_cont HStar hHStar_Sq).tendsto.comp hH_within
          have hF_eq : fDivVec f q (algOverallReal p HStar) =
              InformationTheory.pmfFDiv f (algOverallDist p hStar) q :=
            (fDivVec_algOverallReal_eq f p q hHStar_Sq).symm
          rw [hF_eq] at hF_base
          refine hF_base.congr fun k ↦ ?_
          dsimp [Function.comp_def]
          have h1 := fDivVec_algOverallReal_eq f p q (hHseq_Sq (φ k))
          have h2 : (fun n ↦ ((hHseq_Sq (φ k) n).1.toPMF)) = hseq (φ k) := by
            ext n x; exact (hseq (φ k) n).toPMF_toProbDist ▸ rfl
          rw [h2] at h1; exact h1.symm
        have hc_le : c ≤ InformationTheory.pmfFDiv f (algOverallDist p hStar) q :=
          ge_of_tendsto hF_lim (Eventually.of_forall fun k ↦ (hclt (φ k)).le)
        have hcontra := hc_le.trans (pmfFDiv_algOverallDist_le_gammaBound f p q hStar_feas)
        exact not_lt_of_ge hcontra hc1
      obtain ⟨k, hk⟩ := hex
      have hlt_k : δ₀ < δ₀ + 1 / ((k : ℝ) + 1) := lt_add_of_pos_right δ₀ (by positivity)
      filter_upwards [isOpen_Iio.mem_nhds hlt_k] with δ hδ
      exact ((monotone_gammaBound f p q hδ.le).trans hk).trans_lt hc2

/-- Continuity of `gammaBound f p q` on `[0, ∞)` when `f` is convex on `(0, ∞)` with `f 1 = 0`. -/
theorem continuousOn_gammaBound {V : Type*} [Fintype V] {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) (p q : PMF V) :
    ContinuousOn (gammaBound f p q) (Set.Ici (0 : ℝ)) :=
  (continuous_gammaBound hf hf1 p q).continuousOn

/-- Vanishing at zero: `gammaBound f p q 0 = 0` whenever `f` is convex on `(0, ∞)`, `f 1 = 0`, and
`f` has a strict supporting line at `1`. -/
theorem gammaBound_zero_eq_zero {V : Type*} [Fintype V] {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (hstrict : InformationTheory.HasStrictSupportingLineAtOne f) (p q : PMF V) :
    gammaBound f p q 0 = 0 := by
  refine le_antisymm ?_ zero_le
  refine iSup₂_le fun h hh ↦ ?_
  have hconst : h = fun _ ↦ q := by
    ext n x
    have h0 : InformationTheory.pmfFDiv f (h n) q = 0 := by
      have hle := hh n
      rw [isFeasibleDiv_iff, ENNReal.ofReal_zero] at hle
      exact le_antisymm hle zero_le
    rw [(InformationTheory.pmfFDiv_eq_zero_iff hf hf1 hstrict).mp h0]
  rw [hconst, algOverallDist_const, InformationTheory.pmfFDiv_self hf1 q]

/-- **Controlled overall divergence bound**: for any convex generator `f` on `(0, ∞)` with
`f 1 = 0` admitting a strict supporting line at `1`, and any draft and verifier distributions
`p q : PMF V`, the function `Γ := gammaBound f p q` is continuous and monotone on `[0, ∞)` with
`Γ 0 = 0`, and for every `δ ≥ 0` the overall algorithm distribution using the constrained-optimal
proportional family satisfies `D_f(h_alg ‖ q) ≤ min (Γ δ) (D_f(p ‖ q))`. -/
theorem hbound_theorem {V : Type*} [Fintype V] [DecidableEq V] {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (hstrict : InformationTheory.HasStrictSupportingLineAtOne f) (p q : PMF V) :
    let Γ : ℝ → ℝ≥0∞ := gammaBound f p q
    ContinuousOn Γ (Set.Ici (0 : ℝ)) ∧ MonotoneOn Γ (Set.Ici (0 : ℝ)) ∧ Γ 0 = 0 ∧
      ∀ δ : ℝ, 0 ≤ δ →
        let hOpt : V → PMF V := fun n ↦ propDist q n (optGamma q f δ n)
        (∀ i : V, (algOverallDist p hOpt i).toReal =
          ∑ n : V, (p n).toReal *
            ((if i = n then specAcceptRate p (hOpt n) n else 0) +
              (1 - specAcceptRate p (hOpt n) n) * (specRecoverDist p (hOpt n) i).toReal)) ∧
        InformationTheory.pmfFDiv f (algOverallDist p hOpt) q ≤
          min (Γ δ) (InformationTheory.pmfFDiv f p q) := by
  refine ⟨continuousOn_gammaBound hf hf1 p q, monotoneOn_gammaBound f p q,
    gammaBound_zero_eq_zero hf hf1 hstrict p q, fun δ _ ↦ ?_⟩
  exact ⟨fun i ↦ algOverallDist_apply_toReal p _ i,
    pmfFDiv_algOverallDist_optGamma_le_min hf hf1 p q δ⟩

/-- **KL specialization of the controlled overall divergence bound**: instantiation of
`hbound_theorem` to `f(t) = t * Real.log t`, expressed via `InformationTheory.klDiv` on the
discrete measurable space `⊤`. -/
theorem hbound_theorem_kl {V : Type*} [Fintype V] [DecidableEq V] (p q : PMF V) :
    let f : ℝ → ℝ := fun t ↦ t * Real.log t
    let Γ : ℝ → ℝ≥0∞ := gammaBound f p q
    ContinuousOn Γ (Set.Ici (0 : ℝ)) ∧ MonotoneOn Γ (Set.Ici (0 : ℝ)) ∧ Γ 0 = 0 ∧
      ∀ δ : ℝ, 0 ≤ δ →
        let hOpt : V → PMF V := fun n ↦ propDist q n (optGamma q f δ n)
        @InformationTheory.klDiv V ⊤
            (@PMF.toMeasure V ⊤ (algOverallDist p hOpt)) (@PMF.toMeasure V ⊤ q) ≤
          min (Γ δ)
            (@InformationTheory.klDiv V ⊤ (@PMF.toMeasure V ⊤ p) (@PMF.toMeasure V ⊤ q)) := by
  let f : ℝ → ℝ := fun t ↦ t * Real.log t
  have hcvx : ConvexOn ℝ (Set.Ioi (0 : ℝ)) f :=
    convexOn_mul_log.subset (Ioi_subset_Ici le_rfl) (convex_Ioi (0 : ℝ))
  have hf1 : f 1 = 0 := by simp [f]
  obtain ⟨hcont, hmono, hzero, hbd⟩ := hbound_theorem hcvx hf1
    InformationTheory.hasStrictSupportingLineAtOne_mul_log p q
  refine ⟨hcont, hmono, hzero, fun δ hδ ↦ ?_⟩
  simpa only [f, ← InformationTheory.pmfFDiv_mul_log_eq_klDiv] using (hbd δ hδ).2

end GammaBound

/-! ### Non-vacuity and sharpness witnesses on `Fin 3` -/

section Witnesses

/-- Three-outcome probability mass function `(a, b, c)` on `Fin 3`. -/
noncomputable def fin3PMF (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hsum : a + b + c = 1) : PMF (Fin 3) :=
  let v : Fin 3 → ℝ := fun i ↦ if i = 0 then a else if i = 1 then b else c
  have hv : ProbabilityTheory.IsProbDist v := by
    rw [ProbabilityTheory.isProbDist_iff]
    refine ⟨fun i ↦ ?_, by rw [Fin.sum_univ_three]; simpa [v] using hsum⟩
    fin_cases i <;> simpa [v]
  hv.toPMF

/-- Definitional unfolding of `fin3PMF`. -/
theorem fin3PMF_def (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hsum : a + b + c = 1) :
    fin3PMF a b c ha hb hc hsum =
      (show ProbabilityTheory.IsProbDist
          (fun i : Fin 3 ↦ if i = 0 then a else if i = 1 then b else c) from by
        rw [ProbabilityTheory.isProbDist_iff]
        refine ⟨fun i ↦ ?_, by rw [Fin.sum_univ_three]; simpa using hsum⟩
        fin_cases i <;> simpa).toPMF := rfl

@[simp]
private lemma fin3PMF_toReal_zero (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hsum : a + b + c = 1) : (fin3PMF a b c ha hb hc hsum 0).toReal = a := by
  rw [fin3PMF, ProbabilityTheory.IsProbDist.toReal_toPMF_apply]; norm_num

@[simp]
private lemma fin3PMF_toReal_one (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hsum : a + b + c = 1) : (fin3PMF a b c ha hb hc hsum 1).toReal = b := by
  rw [fin3PMF, ProbabilityTheory.IsProbDist.toReal_toPMF_apply]; norm_num

@[simp]
private lemma fin3PMF_toReal_two (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hsum : a + b + c = 1) : (fin3PMF a b c ha hb hc hsum 2).toReal = c := by
  rw [fin3PMF, ProbabilityTheory.IsProbDist.toReal_toPMF_apply]; norm_num

/-- **Non-degenerate `Fin 3` KL non-vacuity witness**: for `f(t) = t * Real.log t`, non-uniform
distributions `p = (1/2, 1/4, 1/4)` and `q = (1/4, 1/4, 1/2)`, and `δ = 1/10`, the optimal
proportional family `hOpt` satisfies `0 < D_KL(h_alg ‖ q) < D_KL(p ‖ q)` and
`D_KL(h_alg ‖ q) ≤ min (Γ δ) (D_KL(p ‖ q))`. -/
theorem hbound_fin_three_witness :
    let f : ℝ → ℝ := fun t ↦ t * Real.log t
    let p : PMF (Fin 3) := fin3PMF (1 / 2) (1 / 4) (1 / 4) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    let q : PMF (Fin 3) := fin3PMF (1 / 4) (1 / 4) (1 / 2) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    let hOpt : Fin 3 → PMF (Fin 3) := fun n ↦ propDist q n (optGamma q f (1 / 10) n)
    p ≠ q ∧ 0 < InformationTheory.pmfFDiv f (algOverallDist p hOpt) q ∧
      InformationTheory.pmfFDiv f (algOverallDist p hOpt) q < InformationTheory.pmfFDiv f p q ∧
      InformationTheory.pmfFDiv f (algOverallDist p hOpt) q ≤
        min (gammaBound f p q (1 / 10)) (InformationTheory.pmfFDiv f p q) := by
  extract_lets f p q hOpt
  have hcvx : ConvexOn ℝ (Set.Ioi (0 : ℝ)) f :=
    convexOn_mul_log.subset (Ioi_subset_Ici le_rfl) (convex_Ioi (0 : ℝ))
  have hf1 : f 1 = 0 := by simp [f]
  have hp_ne_q : p ≠ q := fun heq ↦ by
    have h0 := congrArg (fun r : PMF (Fin 3) ↦ (r 0).toReal) heq
    norm_num [p, q] at h0
  have hp0 : (p 0).toReal = 1 / 2 := fin3PMF_toReal_zero _ _ _ _ _ _ _
  have hp1 : (p 1).toReal = 1 / 4 := fin3PMF_toReal_one _ _ _ _ _ _ _
  have hp2 : (p 2).toReal = 1 / 4 := fin3PMF_toReal_two _ _ _ _ _ _ _
  have hq0 : (q 0).toReal = 1 / 4 := fin3PMF_toReal_zero _ _ _ _ _ _ _
  have hq1 : (q 1).toReal = 1 / 4 := fin3PMF_toReal_one _ _ _ _ _ _ _
  have hq2 : (q 2).toReal = 1 / 2 := fin3PMF_toReal_two _ _ _ _ _ _ _
  have hq0_pos : 0 < (q 0).toReal := by rw [hq0]; norm_num
  have hq0_lt1 : (q 0).toReal < 1 := by rw [hq0]; norm_num
  set γ₀ : ℝ := optGamma q f (1 / 10) 0
  have hγ₀_mem := optGamma_mem_Icc hf1 q (1 / 10) 0
  have hprof_half : 1 / 10 < propProfileReal (1 / 4) f (1 / 2) := by
    have hexp : Real.exp (1 / 5) ≤ 5 / 4 := by
      have h1 : (4 / 5 : ℝ) ≤ Real.exp (-(1 / 5 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 5 : ℝ))]
      rw [Real.exp_neg] at h1
      have hpos : 0 < Real.exp (1 / 5) := Real.exp_pos _
      rw [le_inv_comm₀ (by norm_num) hpos] at h1
      linarith
    have hlog : (1 / 5 : ℝ) < Real.log (4 / 3) := by
      rw [← Real.log_exp (1 / 5)]
      exact Real.log_lt_log (Real.exp_pos _) (lt_of_le_of_lt hexp (by norm_num))
    have hprof_eq : propProfileReal (1 / 4) f (1 / 2) = (1 / 2) * Real.log (4 / 3) := by
      rw [propProfileReal_def]; dsimp [f]
      have h1 : (1 / 2 : ℝ) / (1 / 4 : ℝ) = 2 := by norm_num
      have h2 : (1 - (1 / 2 : ℝ)) / (1 - (1 / 4 : ℝ)) = 2 / 3 := by norm_num
      have h3 : Real.log 2 + Real.log (2 / 3) = Real.log (4 / 3) := by
        rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
      rw [h1, h2]; linarith
    linarith
  have hγ₀_lt_half : γ₀ < 1 / 2 := by
    by_contra! hle
    have hmono := monotoneOn_pmfFDiv_propDist hcvx hf1 hq0_lt1
      (a := (1 / 2 : ℝ)) ⟨by rw [hq0]; norm_num, by norm_num⟩
      ⟨hγ₀_mem.1, hγ₀_mem.2⟩ hle
    have hdiv_half : InformationTheory.pmfFDiv f (propDist q 0 (1 / 2)) q =
        ENNReal.ofReal (propProfileReal (1 / 4) f (1 / 2)) := by
      rw [pmfFDiv_propDist_eq_ofReal hcvx hf1 hq0_pos hq0_lt1 ⟨by norm_num, by norm_num⟩, hq0]
    have hopt_feas := pmfFDiv_propDist_optGamma_le hcvx hf1 q (1 / 10) 0
    dsimp only at hmono
    rw [hdiv_half] at hmono
    have hle_real := (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp (hmono.trans hopt_feas)
    linarith
  have hγ₀_gt : 1 / 4 < γ₀ := by
    have hγ₀_lt1 : γ₀ < 1 := lt_of_lt_of_le hγ₀_lt_half (by norm_num)
    have hroot := propProfileReal_optGamma_eq hcvx hf1 hq0_pos (by norm_num) hγ₀_lt1
    rw [hq0] at hroot
    change propProfileReal (1 / 4) f γ₀ = 1 / 10 at hroot
    refine lt_of_le_of_ne (hq0 ▸ hγ₀_mem.1) fun heq ↦ ?_
    rw [← heq, propProfileReal_self hf1 (by norm_num) (by norm_num)] at hroot
    norm_num at hroot
  have hγ₀_pos : 0 ≤ γ₀ := by linarith
  have hγ₀_le1 : γ₀ ≤ 1 := by linarith
  have h00 : (hOpt 0 0).toReal = γ₀ := propDist_toReal_self hγ₀_pos hγ₀_le1 hq0_lt1
  have h01 : (hOpt 0 1).toReal = (1 - γ₀) / 3 := by
    dsimp only [hOpt]
    change (propDist q 0 γ₀ 1).toReal = (1 - γ₀) / 3
    rw [propDist_toReal_ne hγ₀_pos hγ₀_le1 hq0_lt1 (by decide), hq0, hq1]; ring
  have h02 : (hOpt 0 2).toReal = 2 * (1 - γ₀) / 3 := by
    dsimp only [hOpt]
    change (propDist q 0 γ₀ 2).toReal = 2 * (1 - γ₀) / 3
    rw [propDist_toReal_ne hγ₀_pos hγ₀_le1 hq0_lt1 (by decide), hq0, hq2]; ring
  have hp_ne_h0 : p ≠ hOpt 0 := fun heq ↦ by
    have h := congrArg (fun r : PMF (Fin 3) ↦ (r 0).toReal) heq
    rw [hp0, h00] at h; linarith
  have hp0_ne : p 0 ≠ 0 := fun h0 ↦ by rw [h0, ENNReal.toReal_zero] at hp0; norm_num at hp0
  have hp1_ne : p 1 ≠ 0 := fun h0 ↦ by rw [h0, ENNReal.toReal_zero] at hp1; norm_num at hp1
  have hp2_ne : p 2 ≠ 0 := fun h0 ↦ by rw [h0, ENNReal.toReal_zero] at hp2; norm_num at hp2
  have hacc0 : specAcceptRate p (hOpt 0) 0 = 2 * γ₀ := by
    rw [specAcceptRate_apply_of_ne_zero _ _ hp0_ne, h00, hp0,
      min_eq_left (by linarith : γ₀ / (1 / 2) ≤ 1)]
    ring
  have hacc1 : specAcceptRate p (hOpt 1) 1 = 1 := by
    have hq1_lt1 : (q 1).toReal < 1 := by rw [hq1]; norm_num
    have hγ1_mem := optGamma_mem_Icc hf1 q (1 / 10) 1
    rw [specAcceptRate_apply_of_ne_zero _ _ hp1_ne,
      propDist_toReal_self (ENNReal.toReal_nonneg.trans hγ1_mem.1) hγ1_mem.2 hq1_lt1, hp1,
      min_eq_right ((one_le_div (by norm_num)).mpr (by rw [hq1] at hγ1_mem; exact hγ1_mem.1))]
  have hacc2 : specAcceptRate p (hOpt 2) 2 = 1 := by
    have hq2_lt1 : (q 2).toReal < 1 := by rw [hq2]; norm_num
    have hγ2_mem := optGamma_mem_Icc hf1 q (1 / 10) 2
    rw [specAcceptRate_apply_of_ne_zero _ _ hp2_ne,
      propDist_toReal_self (ENNReal.toReal_nonneg.trans hγ2_mem.1) hγ2_mem.2 hq2_lt1, hp2,
      min_eq_right ((one_le_div (by norm_num)).mpr (by rw [hq2] at hγ2_mem; linarith [hγ2_mem.1]))]
  have hrec0 : specRecoverDist p (hOpt 0) = PMF.pure 2 := by
    have hrec0_0 : (specRecoverDist p (hOpt 0) 0).toReal = 0 := by
      rw [specRecoverDist_apply_of_ne hp_ne_h0 0, mul_specAcceptRate_eq_min, h00, hp0,
        min_eq_right (by linarith), sub_self, zero_div]
    have hrec0_1 : (specRecoverDist p (hOpt 0) 1).toReal = 0 := by
      rw [specRecoverDist_apply_of_ne hp_ne_h0 1, mul_specAcceptRate_eq_min, h01, hp1,
        min_eq_right (by linarith), sub_self, zero_div]
    have hrec0_sum := (specRecoverDist p (hOpt 0)).sum_toReal_eq_one
    rw [Fin.sum_univ_three, hrec0_0, hrec0_1, zero_add, zero_add] at hrec0_sum
    ext i
    apply (ENNReal.toReal_eq_toReal_iff' ((specRecoverDist p (hOpt 0)).apply_ne_top i)
      ((PMF.pure (2 : Fin 3)).apply_ne_top i)).mp
    fin_cases i <;> dsimp <;> simp [hrec0_0, hrec0_1, hrec0_sum]
  have halg0 : (algOverallDist p hOpt 0).toReal = γ₀ := by
    rw [algOverallDist_apply_toReal, Fin.sum_univ_three]
    simp [hp0, hp1, hp2, hacc0, hacc1, hacc2, hrec0]
  have halg1 : (algOverallDist p hOpt 1).toReal = 1 / 4 := by
    rw [algOverallDist_apply_toReal, Fin.sum_univ_three]
    simp [hp0, hp1, hp2, hacc0, hacc1, hacc2, hrec0]
  have halg2 : (algOverallDist p hOpt 2).toReal = 3 / 4 - γ₀ := by
    rw [algOverallDist_apply_toReal, Fin.sum_univ_three]
    simp [hp0, hp1, hp2, hacc0, hacc1, hacc2, hrec0]; ring
  have hdiv_pos : 0 < InformationTheory.pmfFDiv f (algOverallDist p hOpt) q := by
    rw [pos_iff_ne_zero]; intro hz
    have heq := (InformationTheory.pmfFDiv_eq_zero_iff hcvx hf1
      InformationTheory.hasStrictSupportingLineAtOne_mul_log).mp hz
    have hpt := congrArg (fun r : PMF (Fin 3) ↦ (r 0).toReal) heq
    rw [halg0, hq0] at hpt; linarith
  have hdiv_lt : InformationTheory.pmfFDiv f (algOverallDist p hOpt) q <
      InformationTheory.pmfFDiv f p q := by
    have hsupp_q : ∀ r : PMF (Fin 3), r.support ⊆ q.support := fun r i _ ↦ by
      rw [PMF.mem_support_iff]; intro hqi
      fin_cases i <;> dsimp at hqi
      · rw [hqi, ENNReal.toReal_zero] at hq0; norm_num at hq0
      · rw [hqi, ENNReal.toReal_zero] at hq1; norm_num at hq1
      · rw [hqi, ENNReal.toReal_zero] at hq2; norm_num at hq2
    have ha : ∀ t > 0, (1 : ℝ) * (t - 1) ≤ f t := fun t ht ↦ by
      rcases eq_or_ne t 1 with rfl | ht1
      · simp [hf1]
      · have hlog := Real.log_lt_sub_one_of_pos (inv_pos.mpr ht) (inv_ne_one.mpr ht1)
        rw [Real.log_inv] at hlog
        have hmul := mul_lt_mul_of_pos_left hlog ht
        rw [mul_sub, mul_one, mul_inv_cancel₀ ht.ne'] at hmul
        linarith
    rw [InformationTheory.pmfFDiv_eq_sum_fDivShifted hcvx hf1 ha (hsupp_q _),
      InformationTheory.pmfFDiv_eq_sum_fDivShifted hcvx hf1 ha (hsupp_q _),
      Fin.sum_univ_three, Fin.sum_univ_three]
    have h0_lt : q 0 *
          InformationTheory.fDivShifted f 1 ((algOverallDist p hOpt 0).toReal / (q 0).toReal) <
        q 0 * InformationTheory.fDivShifted f 1 ((p 0).toReal / (q 0).toReal) := by
      have hq0_ne : q 0 ≠ 0 := fun h0 ↦ by rw [h0, ENNReal.toReal_zero] at hq0; norm_num at hq0
      refine ENNReal.mul_lt_mul_right hq0_ne (q.apply_ne_top 0) ?_
      rw [halg0, hp0, hq0]
      have hu_eq : γ₀ / (1 / 4 : ℝ) = 4 * γ₀ := by ring
      have hp_eq : (1 / 2 : ℝ) / (1 / 4 : ℝ) = 2 := by norm_num
      rw [hu_eq, hp_eq,
        InformationTheory.fDivShifted_of_pos f 1 (by linarith : 0 < 4 * γ₀),
        InformationTheory.fDivShifted_of_pos f 1 (by norm_num : (0 : ℝ) < 2)]
      set g : ℝ → ℝ := fun t ↦ f t - 1 * (t - 1)
      have hg2_pos : 0 < g 2 := by
        have hlt : Real.exp (1 / 2) < 2 := by
          have h1 : (1 / 2 : ℝ) < Real.exp (-(1 / 2 : ℝ)) := by
            linarith [Real.add_one_lt_exp (by norm_num : (-(1 / 2 : ℝ)) ≠ 0)]
          rw [Real.exp_neg] at h1
          have hpos : 0 < Real.exp (1 / 2) := Real.exp_pos _
          rw [lt_inv_comm₀ (by norm_num) hpos] at h1
          linarith
        have hlog2 : 1 / 2 < Real.log 2 := by
          rw [← Real.log_exp (1 / 2)]
          exact Real.log_lt_log (Real.exp_pos _) hlt
        dsimp [g, f]; linarith
      have hg_cvx : ConvexOn ℝ (Set.Ioi 0) g := by
        refine ⟨convex_Ioi 0, fun x hx y hy u v hu hv huv ↦ ?_⟩
        have h := hcvx.2 hx hy hu hv huv
        simp only [smul_eq_mul] at h ⊢
        have hlin : u * (1 * (x - 1)) + v * (1 * (y - 1)) = 1 * (u * x + v * y - 1) := by
          linear_combination -1 * huv
        linarith
      have hcomb := hg_cvx.2 (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 2)
        (by linarith : 0 ≤ 2 - 4 * γ₀) (by linarith : 0 ≤ 4 * γ₀ - 1) (by ring)
      have hcomb_pt : (2 - 4 * γ₀) • (1 : ℝ) + (4 * γ₀ - 1) • (2 : ℝ) = 4 * γ₀ := by
        simp only [smul_eq_mul]; ring
      have hg1_zero : g 1 = 0 := by simp [g, hf1]
      rw [hcomb_pt, smul_eq_mul, smul_eq_mul, hg1_zero, mul_zero, zero_add] at hcomb
      have hstrict_lt : g (4 * γ₀) < g 2 := hcomb.trans_lt (by nlinarith)
      exact (ENNReal.ofReal_lt_ofReal_iff hg2_pos).mpr hstrict_lt
    have h1_eq : q 1 *
          InformationTheory.fDivShifted f 1 ((algOverallDist p hOpt 1).toReal / (q 1).toReal) =
        q 1 * InformationTheory.fDivShifted f 1 ((p 1).toReal / (q 1).toReal) := by
      rw [halg1, hp1, hq1]
    have h2_le : q 2 *
          InformationTheory.fDivShifted f 1 ((algOverallDist p hOpt 2).toReal / (q 2).toReal) ≤
        q 2 * InformationTheory.fDivShifted f 1 ((p 2).toReal / (q 2).toReal) := by
      refine mul_le_mul_of_nonneg_left ?_ zero_le
      rw [halg2, hp2, hq2]
      exact InformationTheory.antitoneOn_fDivShifted_Icc_zero_one hcvx hf1 ha
        ⟨by norm_num, by norm_num⟩ ⟨by linarith, by linarith⟩ (by linarith)
    have h12_ne_top :
        q 1 * InformationTheory.fDivShifted f 1 ((p 1).toReal / (q 1).toReal) +
          q 2 * InformationTheory.fDivShifted f 1 ((p 2).toReal / (q 2).toReal) ≠ ⊤ := by
      refine ENNReal.add_ne_top.mpr ⟨?_, ?_⟩
      · rw [hp1, hq1, div_self (by norm_num), InformationTheory.fDivShifted_one hf1, mul_zero]
        exact ENNReal.zero_ne_top
      · rw [hp2, hq2, show (1 / 4 : ℝ) / (1 / 2 : ℝ) = 1 / 2 by norm_num,
          InformationTheory.fDivShifted_of_pos f 1 (by norm_num)]
        exact ENNReal.mul_ne_top (q.apply_ne_top 2) ENNReal.ofReal_ne_top
    calc q 0 * InformationTheory.fDivShifted f 1
            ((algOverallDist p hOpt 0).toReal / (q 0).toReal) +
          q 1 * InformationTheory.fDivShifted f 1
            ((algOverallDist p hOpt 1).toReal / (q 1).toReal) +
          q 2 * InformationTheory.fDivShifted f 1
            ((algOverallDist p hOpt 2).toReal / (q 2).toReal)
        = q 0 * InformationTheory.fDivShifted f 1
            ((algOverallDist p hOpt 0).toReal / (q 0).toReal) +
          (q 1 * InformationTheory.fDivShifted f 1 ((p 1).toReal / (q 1).toReal) +
            q 2 * InformationTheory.fDivShifted f 1
              ((algOverallDist p hOpt 2).toReal / (q 2).toReal)) := by rw [h1_eq, add_assoc]
      _ ≤ q 0 * InformationTheory.fDivShifted f 1
            ((algOverallDist p hOpt 0).toReal / (q 0).toReal) +
          (q 1 * InformationTheory.fDivShifted f 1 ((p 1).toReal / (q 1).toReal) +
            q 2 * InformationTheory.fDivShifted f 1 ((p 2).toReal / (q 2).toReal)) :=
          add_le_add_right (add_le_add_right h2_le _) _
      _ < q 0 * InformationTheory.fDivShifted f 1 ((p 0).toReal / (q 0).toReal) +
          (q 1 * InformationTheory.fDivShifted f 1 ((p 1).toReal / (q 1).toReal) +
            q 2 * InformationTheory.fDivShifted f 1 ((p 2).toReal / (q 2).toReal)) :=
          ENNReal.add_lt_add_right h12_ne_top h0_lt
      _ = q 0 * InformationTheory.fDivShifted f 1 ((p 0).toReal / (q 0).toReal) +
          q 1 * InformationTheory.fDivShifted f 1 ((p 1).toReal / (q 1).toReal) +
          q 2 * InformationTheory.fDivShifted f 1 ((p 2).toReal / (q 2).toReal) := by
          rw [add_assoc]
  exact ⟨hp_ne_q, hdiv_pos, hdiv_lt, pmfFDiv_algOverallDist_optGamma_le_min hcvx hf1 p q (1 / 10)⟩

/-- **Sharpness counterexample at `δ = 0` without a strict supporting line**: for the flat-bottom
convex generator `f(t) = max 0 (|t - 1| - 1/2)`, `q = (1/3, 1/3, 1/3)`, `p = (1/10, 1/2, 2/5)`,
and `h = (q, (1/2, 1/6, 1/3), (1/2, 1/3, 1/6))` on `Fin 3`, every `h n` has `pmfFDiv f (h n) q = 0`
(so `h ∈ feasibleFamilies q f 0`), yet `algOverallDist p h = (2/3, 1/6, 1/6)` satisfies
`pmfFDiv f p q = 1 / 15 < 1 / 6 = pmfFDiv f (algOverallDist p h) q ≤ gammaBound f p q 0` (so both
`Γ(0) > 0` and `D_f(h_alg ‖ q) > D_f(p ‖ q)` for arbitrary `h ∈ H_0`). -/
theorem theorem3_gamma_zero_flat_counterexample :
    let f : ℝ → ℝ := fun t ↦ max 0 (|t - 1| - 1 / 2)
    let q : PMF (Fin 3) := fin3PMF (1 / 3) (1 / 3) (1 / 3) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    let p : PMF (Fin 3) := fin3PMF (1 / 10) (1 / 2) (2 / 5) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    let h₁ : PMF (Fin 3) := fin3PMF (1 / 2) (1 / 6) (1 / 3) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    let h₂ : PMF (Fin 3) := fin3PMF (1 / 2) (1 / 3) (1 / 6) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    let h : Fin 3 → PMF (Fin 3) := fun n ↦ if n = 0 then q else if n = 1 then h₁ else h₂
    ConvexOn ℝ (Set.Ioi 0) f ∧ f 1 = 0 ∧ h ∈ feasibleFamilies q f 0 ∧
      (algOverallDist p h 0).toReal = 2 / 3 ∧
      (algOverallDist p h 1).toReal = 1 / 6 ∧
      (algOverallDist p h 2).toReal = 1 / 6 ∧
      InformationTheory.pmfFDiv f (algOverallDist p h) q = 1 / 6 ∧
      InformationTheory.pmfFDiv f p q = 1 / 15 ∧
      InformationTheory.pmfFDiv f p q < InformationTheory.pmfFDiv f (algOverallDist p h) q ∧
      (1 / 6 : ℝ≥0∞) ≤ gammaBound f p q 0 ∧ 0 < gammaBound f p q 0 := by
  extract_lets f q p h₁ h₂ h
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
  have hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := by
    have hc : Continuous f := by dsimp [f]; fun_prop
    exact (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hq0 : (q 0).toReal = 1 / 3 := fin3PMF_toReal_zero _ _ _ _ _ _ _
  have hq1 : (q 1).toReal = 1 / 3 := fin3PMF_toReal_one _ _ _ _ _ _ _
  have hq2 : (q 2).toReal = 1 / 3 := fin3PMF_toReal_two _ _ _ _ _ _ _
  have hp0 : (p 0).toReal = 1 / 10 := fin3PMF_toReal_zero _ _ _ _ _ _ _
  have hp1 : (p 1).toReal = 1 / 2 := fin3PMF_toReal_one _ _ _ _ _ _ _
  have hp2 : (p 2).toReal = 2 / 5 := fin3PMF_toReal_two _ _ _ _ _ _ _
  have h10 : (h₁ 0).toReal = 1 / 2 := fin3PMF_toReal_zero _ _ _ _ _ _ _
  have h11 : (h₁ 1).toReal = 1 / 6 := fin3PMF_toReal_one _ _ _ _ _ _ _
  have h12 : (h₁ 2).toReal = 1 / 3 := fin3PMF_toReal_two _ _ _ _ _ _ _
  have h20 : (h₂ 0).toReal = 1 / 2 := fin3PMF_toReal_zero _ _ _ _ _ _ _
  have h21 : (h₂ 1).toReal = 1 / 3 := fin3PMF_toReal_one _ _ _ _ _ _ _
  have h22 : (h₂ 2).toReal = 1 / 6 := fin3PMF_toReal_two _ _ _ _ _ _ _
  have hq_ne0 : ∀ i : Fin 3, q i ≠ 0 := fun i hqi ↦ by
    fin_cases i <;> dsimp at hqi
    · rw [hqi, ENNReal.toReal_zero] at hq0; norm_num at hq0
    · rw [hqi, ENNReal.toReal_zero] at hq1; norm_num at hq1
    · rw [hqi, ENNReal.toReal_zero] at hq2; norm_num at hq2
  have hsupp_q : ∀ r : PMF (Fin 3), r.support ⊆ q.support := fun r i _ ↦
    (q.mem_support_iff i).mpr (hq_ne0 i)
  have hfeas : h ∈ feasibleFamilies q f 0 := fun n ↦ by
    rw [isFeasibleDiv_iff, ENNReal.ofReal_zero]
    fin_cases n <;> dsimp
    · have h0_eq : h 0 = q := by simp [h]
      rw [h0_eq, InformationTheory.pmfFDiv_self hf1 q]
    · have h1_eq : h 1 = h₁ := by simp [h]
      rw [h1_eq, InformationTheory.pmfFDiv_eq_ofReal_sum hcvx hf1 hcont0 (hsupp_q _),
        Fin.sum_univ_three, ite_eq_right (hq_ne0 0), ite_eq_right (hq_ne0 1),
        ite_eq_right (hq_ne0 2), hq0, hq1, hq2, h10, h11, h12]
      dsimp [f]; norm_num
    · have h2_eq : h 2 = h₂ := by simp [h]
      rw [h2_eq, InformationTheory.pmfFDiv_eq_ofReal_sum hcvx hf1 hcont0 (hsupp_q _),
        Fin.sum_univ_three, ite_eq_right (hq_ne0 0), ite_eq_right (hq_ne0 1),
        ite_eq_right (hq_ne0 2), hq0, hq1, hq2, h20, h21, h22]
      dsimp [f]; norm_num
  have hp_ne0 : ∀ i : Fin 3, p i ≠ 0 := fun i hpi ↦ by
    fin_cases i <;> dsimp at hpi
    · rw [hpi, ENNReal.toReal_zero] at hp0; norm_num at hp0
    · rw [hpi, ENNReal.toReal_zero] at hp1; norm_num at hp1
    · rw [hpi, ENNReal.toReal_zero] at hp2; norm_num at hp2
  have hacc_q_0 : specAcceptRate p q 0 = 1 := by
    rw [specAcceptRate_apply_of_ne_zero _ _ (hp_ne0 0), hp0, hq0]; norm_num
  have hacc_h1_0 : specAcceptRate p h₁ 0 = 1 := by
    rw [specAcceptRate_apply_of_ne_zero _ _ (hp_ne0 0), hp0, h10]; norm_num
  have hacc_h1_1 : specAcceptRate p h₁ 1 = 1 / 3 := by
    rw [specAcceptRate_apply_of_ne_zero _ _ (hp_ne0 1), hp1, h11]; norm_num
  have hacc_h1_2 : specAcceptRate p h₁ 2 = 5 / 6 := by
    rw [specAcceptRate_apply_of_ne_zero _ _ (hp_ne0 2), hp2, h12]; norm_num
  have hacc_h2_0 : specAcceptRate p h₂ 0 = 1 := by
    rw [specAcceptRate_apply_of_ne_zero _ _ (hp_ne0 0), hp0, h20]; norm_num
  have hacc_h2_1 : specAcceptRate p h₂ 1 = 2 / 3 := by
    rw [specAcceptRate_apply_of_ne_zero _ _ (hp_ne0 1), hp1, h21]; norm_num
  have hacc_h2_2 : specAcceptRate p h₂ 2 = 5 / 12 := by
    rw [specAcceptRate_apply_of_ne_zero _ _ (hp_ne0 2), hp2, h22]; norm_num
  have hne_h1 : p ≠ h₁ := fun heq ↦ by
    have hr := congrArg (fun r : PMF (Fin 3) ↦ (r 0).toReal) heq
    rw [hp0, h10] at hr; norm_num at hr
  have hne_h2 : p ≠ h₂ := fun heq ↦ by
    have hr := congrArg (fun r : PMF (Fin 3) ↦ (r 0).toReal) heq
    rw [hp0, h20] at hr; norm_num at hr
  have hrec_h1 : specRecoverDist p h₁ = PMF.pure 0 := by
    have hrej1 : expectedRejectRate p (specAcceptRate p h₁) = 2 / 5 := by
      rw [expectedRejectRate_def, Fin.sum_univ_three, hacc_h1_0, hacc_h1_1, hacc_h1_2, hp0, hp1,
        hp2]
      norm_num
    ext i
    apply (ENNReal.toReal_eq_toReal_iff' ((specRecoverDist p h₁).apply_ne_top i)
      ((PMF.pure (0 : Fin 3)).apply_ne_top i)).mp
    rw [specRecoverDist_apply_of_ne hne_h1 i, hrej1]
    fin_cases i <;> dsimp
    · rw [h10, hp0, hacc_h1_0]; norm_num
    · rw [h11, hp1, hacc_h1_1]; norm_num
    · rw [h12, hp2, hacc_h1_2]; norm_num
  have hrec_h2 : specRecoverDist p h₂ = PMF.pure 0 := by
    have hrej2 : expectedRejectRate p (specAcceptRate p h₂) = 2 / 5 := by
      rw [expectedRejectRate_def, Fin.sum_univ_three, hacc_h2_0, hacc_h2_1, hacc_h2_2, hp0, hp1,
        hp2]
      norm_num
    ext i
    apply (ENNReal.toReal_eq_toReal_iff' ((specRecoverDist p h₂).apply_ne_top i)
      ((PMF.pure (0 : Fin 3)).apply_ne_top i)).mp
    rw [specRecoverDist_apply_of_ne hne_h2 i, hrej2]
    fin_cases i <;> dsimp
    · rw [h20, hp0, hacc_h2_0]; norm_num
    · rw [h21, hp1, hacc_h2_1]; norm_num
    · rw [h22, hp2, hacc_h2_2]; norm_num
  have hh0 : h 0 = q := by simp [h]
  have hh1 : h 1 = h₁ := by simp [h]
  have hh2 : h 2 = h₂ := by simp [h]
  have halg0 : (algOverallDist p h 0).toReal = 2 / 3 := by
    rw [algOverallDist_apply_toReal, Fin.sum_univ_three, hh0, hh1, hh2, hp0, hp1, hp2,
      hacc_q_0, hacc_h1_1, hacc_h2_2, hrec_h1, hrec_h2]
    simp; norm_num
  have halg1 : (algOverallDist p h 1).toReal = 1 / 6 := by
    rw [algOverallDist_apply_toReal, Fin.sum_univ_three, hh0, hh1, hh2, hp0, hp1, hp2,
      hacc_q_0, hacc_h1_1, hacc_h2_2, hrec_h1, hrec_h2]
    simp; norm_num
  have halg2 : (algOverallDist p h 2).toReal = 1 / 6 := by
    rw [algOverallDist_apply_toReal, Fin.sum_univ_three, hh0, hh1, hh2, hp0, hp1, hp2,
      hacc_q_0, hacc_h1_1, hacc_h2_2, hrec_h1, hrec_h2]
    simp; norm_num
  have hdiv : InformationTheory.pmfFDiv f (algOverallDist p h) q = 1 / 6 := by
    rw [InformationTheory.pmfFDiv_eq_ofReal_sum hcvx hf1 hcont0 (hsupp_q _),
      Fin.sum_univ_three, ite_eq_right (hq_ne0 0), ite_eq_right (hq_ne0 1),
      ite_eq_right (hq_ne0 2), halg0, halg1, halg2, hq0, hq1, hq2]
    dsimp [f]; norm_num [ENNReal.ofReal_div_of_pos]
  have hdiv_p : InformationTheory.pmfFDiv f p q = 1 / 15 := by
    rw [InformationTheory.pmfFDiv_eq_ofReal_sum hcvx hf1 hcont0 (hsupp_q _),
      Fin.sum_univ_three, ite_eq_right (hq_ne0 0), ite_eq_right (hq_ne0 1),
      ite_eq_right (hq_ne0 2), hp0, hp1, hp2, hq0, hq1, hq2]
    dsimp [f]; norm_num [ENNReal.ofReal_div_of_pos]
  have hdiv_p_lt : InformationTheory.pmfFDiv f p q <
      InformationTheory.pmfFDiv f (algOverallDist p h) q := by
    rw [hdiv_p, hdiv, one_div, one_div, ENNReal.inv_lt_inv]; norm_num
  have hbd : (1 / 6 : ℝ≥0∞) ≤ gammaBound f p q 0 :=
    hdiv ▸ pmfFDiv_algOverallDist_le_gammaBound f p q hfeas
  have hpos : 0 < gammaBound f p q 0 :=
    lt_of_lt_of_le (ENNReal.div_pos one_ne_zero (by norm_num)) hbd
  exact ⟨hcvx, hf1, hfeas, halg0, halg1, halg2, hdiv, hdiv_p, hdiv_p_lt, hbd, hpos⟩

end Witnesses

end Papers.arxiv_2604_04987
