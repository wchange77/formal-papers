module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asterios Tsiourvas, Wei Sun, Georgia
   Perakis, "Causal LLM Routing: End-to-End Regret Minimization from Observational Data",
   arXiv:2505.16037 (v1), https://arxiv.org/abs/2505.16037v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import Papers.arxiv_2505_16037.Defs

import TauCeti.InformationTheory.KullbackLeibler.Pinsker

/-!
# Classification-Based Cross-Entropy Upper Bound on Routing Regret

Optimality of point-mass argmax policies for population and empirical regret, canonical bridge
from `Convexity.StdSimplex ℝ T` to `PMF T` and discrete cross-entropy / Kullback–Leibler
divergence, and the full proof of the classification-based cross-entropy regret upper bound via
simplex $\ell_1$-Lipschitz continuity and Pinsker's inequality, formalized under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2505_16037.populationRegret_eq_zero_of_isOptimalTreatment`,
  `Papers.arxiv_2505_16037.isLeast_populationRegret`,
  `Papers.arxiv_2505_16037.empiricalRegret_eq_zero_iff`,
  `Papers.arxiv_2505_16037.isLeast_empiricalRegret`: optimality of pointwise argmax routing
  policies for population and empirical decision-making regret.
- `Papers.arxiv_2505_16037.simplexToPMF`,
  `Papers.arxiv_2505_16037.oneHotCrossEntropy`,
  `Papers.arxiv_2505_16037.pmfCrossEntropy_pure_simplexToPMF_eq_ofReal`,
  `Papers.arxiv_2505_16037.klDiv_pure_simplexToPMF_eq_pmfCrossEntropy`,
  `Papers.arxiv_2505_16037.discreteKLDiv_single_eq_oneHotCrossEntropy`: probability mass
  function realization of simplex distributions and equivalence between one-hot cross-entropy and
  Kullback–Leibler divergence from a Dirac point mass.
- `Papers.arxiv_2505_16037.optimalUtility_sub_simplexUtility_le_l1Dist`,
  `Papers.arxiv_2505_16037.simplexL1Dist_single_le_sqrt_two_mul_oneHotCrossEntropy`,
  `Papers.arxiv_2505_16037.stochasticEmpiricalRegret_le_crossEntropy_bound`,
  `Papers.arxiv_2505_16037.ofReal_stochasticEmpiricalRegret_le_pmfCrossEntropy_bound`,
  `Papers.arxiv_2505_16037.softmaxSurrogateRegret_le_crossEntropy_bound`,
  `Papers.arxiv_2505_16037.populationStochasticRegret_le_crossEntropy_bound`: step-by-step
  Lipschitz and Pinsker inequalities and the resulting cross-entropy upper bounds on empirical,
  extended-real, softmax-surrogate, and population stochastic routing regret.

## Source correspondence

In `neurips_2024.tex` (`arXiv:2505.16037v1`):
- Section 2.2, Equations (1)–(2) (lines 207–222):
  `populationRegret_eq_zero_of_isOptimalTreatment`, `isLeast_populationRegret`,
  `isMinOn_populationRegret_optimalTreatment`, `empiricalRegret_eq_zero_of_isOptimalTreatment`,
  `empiricalRegret_eq_zero_iff`, `isLeast_empiricalRegret`,
  `isMinOn_empiricalRegret_optimalTreatment`.
- Section 2.2, Proposition 1 (lines 249–256) and Appendix A
  (Proposition 1 & Proof, lines 784–810):
  - Equation (15) (lines 798–800): `abs_simplexUtility_single_sub_le`,
    `optimalUtility_sub_simplexUtility_le_l1Dist`.
  - Equation (16) (lines 802–805): `klDiv_pure_simplexToPMF_eq_pmfCrossEntropy`,
    `discreteKLDiv_single_eq_oneHotCrossEntropy`, `ofReal_simplexL1Dist_single_le_pmfCrossEntropy`,
    `simplexL1Dist_single_le_sqrt_two_mul_oneHotCrossEntropy`.
  - Equation (17) / Proposition 1 conclusion (lines 252–255, 806–809):
    `stochasticEmpiricalRegret_le_crossEntropy_bound`,
    `ofReal_stochasticEmpiricalRegret_le_pmfCrossEntropy_bound`,
    `softmaxSurrogateRegret_le_crossEntropy_bound`,
    `populationStochasticRegret_le_crossEntropy_bound`.

## Formalization Notes

See `README.md#formalization-notes`. In `stochasticEmpiricalRegret_le_crossEntropy_bound`,
`populationStochasticRegret_le_crossEntropy_bound`, and
`discreteKLDiv_single_eq_oneHotCrossEntropy`, the positivity hypothesis
`0 < (f (x i)).weights (tStar i)` (resp. `0 < q.weights tStar`) guards Mathlib's totalized
`Real.log 0 = 0` and `/ 0 = 0` conventions; the companion theorem
`ofReal_stochasticEmpiricalRegret_le_pmfCrossEntropy_bound` states the bound unconditionally in
`ℝ≥0∞` via `InformationTheory.pmfCrossEntropy` (which evaluates to `∞` when
`(f (x i)).weights (tStar i) = 0`).
-/

public section

namespace Papers.arxiv_2505_16037

open Convexity InformationTheory MeasureTheory
open scoped ENNReal

/-! ### Optimal routing policies minimizing population and empirical regret -/

section OptimalPolicyAndRegretMinimization

variable {Ω X T : Type*} [Fintype T] [Nonempty T]

/-- Any deterministic routing policy `f` that selects an optimal treatment at every query
achieves zero population regret. -/
theorem populationRegret_eq_zero_of_isOptimalTreatment [MeasurableSpace Ω] (μ : Measure Ω)
    (X_rv : Ω → X) (Y : X → T → ℝ) {f : X → T}
    (hf : ∀ x, IsOptimalTreatment Y x (f x)) :
    populationRegret μ X_rv Y f = 0 := by
  rw [populationRegret_def]
  simp [isOptimalTreatment_iff_eq_optimalUtility.mp (hf _)]

/-- The canonical tie-broken selector `optimalTreatment Y` achieves zero population regret. -/
@[simp]
theorem populationRegret_optimalTreatment [LinearOrder T] [MeasurableSpace Ω] (μ : Measure Ω)
    (X_rv : Ω → X) (Y : X → T → ℝ) :
    populationRegret μ X_rv Y (optimalTreatment Y) = 0 :=
  populationRegret_eq_zero_of_isOptimalTreatment μ X_rv Y (isOptimalTreatment_optimalTreatment Y)

/-- Zero is the minimum population regret achievable over all deterministic policies `X → T`. -/
theorem isLeast_populationRegret [MeasurableSpace Ω] (μ : Measure Ω) (X_rv : Ω → X)
    (Y : X → T → ℝ) :
    IsLeast (Set.range (populationRegret μ X_rv Y)) 0 := by
  refine ⟨⟨fun x ↦ (exists_isOptimalTreatment Y x).choose,
    populationRegret_eq_zero_of_isOptimalTreatment μ X_rv Y
      fun x ↦ (exists_isOptimalTreatment Y x).choose_spec⟩, ?_⟩
  rintro _ ⟨f, rfl⟩
  exact populationRegret_nonneg μ X_rv Y f

/-- `optimalTreatment Y` minimizes `populationRegret μ X_rv Y` over all policies `f : X → T`. -/
theorem isMinOn_populationRegret_optimalTreatment [LinearOrder T] [MeasurableSpace Ω]
    (μ : Measure Ω) (X_rv : Ω → X) (Y : X → T → ℝ) :
    IsMinOn (populationRegret μ X_rv Y) Set.univ (optimalTreatment Y) := by
  intro f _
  rw [populationRegret_optimalTreatment]
  exact populationRegret_nonneg μ X_rv Y f

/-- Any deterministic routing policy `f` that selects an optimal treatment on every sampled query
`x i` achieves zero empirical regret. -/
theorem empiricalRegret_eq_zero_of_isOptimalTreatment {n : ℕ} (x : Fin n → X) (Y : X → T → ℝ)
    {f : X → T} (hf : ∀ i, IsOptimalTreatment Y (x i) (f (x i))) :
    empiricalRegret x Y f = 0 := by
  rw [empiricalRegret_def, Finset.sum_eq_zero fun i _ ↦ ?_, mul_zero]
  rw [isOptimalTreatment_iff_eq_optimalUtility.mp (hf i), sub_self]

/-- On a nonempty sample (`0 < n`), empirical regret vanishes if and only if `f` selects an
optimal treatment on every sampled query `x i`. -/
theorem empiricalRegret_eq_zero_iff {n : ℕ} (hn : 0 < n) (x : Fin n → X) (Y : X → T → ℝ)
    (f : X → T) :
    empiricalRegret x Y f = 0 ↔ ∀ i, IsOptimalTreatment Y (x i) (f (x i)) := by
  refine ⟨fun h i ↦ ?_, empiricalRegret_eq_zero_of_isOptimalTreatment x Y⟩
  rw [empiricalRegret_def, mul_eq_zero] at h
  have hsum := h.resolve_left (inv_ne_zero (Nat.cast_ne_zero.mpr hn.ne'))
  have hnn : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      0 ≤ optimalUtility Y (x j) - Y (x j) (f (x j)) :=
    fun j _ ↦ sub_nonneg.mpr (le_optimalUtility Y (x j) (f (x j)))
  have hi := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum i (Finset.mem_univ i)
  exact isOptimalTreatment_iff_eq_optimalUtility.mpr (sub_eq_zero.mp hi).symm

/-- The canonical tie-broken selector `optimalTreatment Y` achieves zero empirical regret. -/
@[simp]
theorem empiricalRegret_optimalTreatment [LinearOrder T] {n : ℕ} (x : Fin n → X) (Y : X → T → ℝ) :
    empiricalRegret x Y (optimalTreatment Y) = 0 :=
  empiricalRegret_eq_zero_of_isOptimalTreatment x Y fun i ↦
    isOptimalTreatment_optimalTreatment Y (x i)

/-- Zero is the minimum empirical regret achievable over all deterministic policies `X → T`. -/
theorem isLeast_empiricalRegret {n : ℕ} (x : Fin n → X) (Y : X → T → ℝ) :
    IsLeast (Set.range (empiricalRegret x Y)) 0 := by
  refine ⟨⟨fun q ↦ (exists_isOptimalTreatment Y q).choose,
    empiricalRegret_eq_zero_of_isOptimalTreatment x Y
      fun i ↦ (exists_isOptimalTreatment Y (x i)).choose_spec⟩, ?_⟩
  rintro _ ⟨f, rfl⟩
  exact empiricalRegret_nonneg x Y f

/-- `optimalTreatment Y` minimizes `empiricalRegret x Y` over all deterministic policies. -/
theorem isMinOn_empiricalRegret_optimalTreatment [LinearOrder T] {n : ℕ} (x : Fin n → X)
    (Y : X → T → ℝ) :
    IsMinOn (empiricalRegret x Y) Set.univ (optimalTreatment Y) := by
  intro f _
  rw [empiricalRegret_optimalTreatment]
  exact empiricalRegret_nonneg x Y f

/-- Embedding a deterministic policy `f : X → T` as one-hot point masses `StdSimplex.single (f q)`
recovers `empiricalRegret x Y f`. -/
theorem stochasticEmpiricalRegret_single_eq_empiricalRegret {n : ℕ} (x : Fin n → X)
    (Y : X → T → ℝ) (f : X → T) :
    stochasticEmpiricalRegret x Y (fun q ↦ StdSimplex.single (f q)) = empiricalRegret x Y f := by
  rw [stochasticEmpiricalRegret_def, empiricalRegret_def]
  simp_rw [simplexUtility_single]

/-- A stochastic policy placing point mass on an optimal treatment at each sampled query achieves
zero stochastic empirical regret. -/
theorem stochasticEmpiricalRegret_eq_zero_of_single_isOptimalTreatment {n : ℕ} (x : Fin n → X)
    (Y : X → T → ℝ) {f : X → StdSimplex ℝ T} {tStar : Fin n → T}
    (hf : ∀ i, f (x i) = StdSimplex.single (tStar i))
    (htStar : ∀ i, IsOptimalTreatment Y (x i) (tStar i)) :
    stochasticEmpiricalRegret x Y f = 0 := by
  rw [stochasticEmpiricalRegret_eq_sum_single x Y f htStar,
    Finset.sum_eq_zero fun i _ ↦ by rw [hf i, sub_self], mul_zero]

end OptimalPolicyAndRegretMinimization

/-! ### Simplex-to-PMF realization and cross-entropy / KL divergence bridge -/

section SimplexPMFAndCrossEntropy

/-- Multiclass cross-entropy loss $\mathrm{CE}(t^*, q) := -\log q(t^*)$ of a simplex distribution
`q : StdSimplex ℝ T` against a target treatment `tStar : T`. -/
@[nolint defsWithUnderscore]
noncomputable def oneHotCrossEntropy {T : Type*} (tStar : T) (q : StdSimplex ℝ T) : ℝ :=
  -Real.log (q.weights tStar)

lemma oneHotCrossEntropy_def {T : Type*} (tStar : T) :
    oneHotCrossEntropy tStar = fun q : StdSimplex ℝ T ↦ -Real.log (q.weights tStar) := by
  rfl

@[simp, grind =]
lemma oneHotCrossEntropy_apply {T : Type*} (tStar : T) (q : StdSimplex ℝ T) :
    oneHotCrossEntropy tStar q = -Real.log (q.weights tStar) := by
  rfl

/-- `oneHotCrossEntropy tStar q` is nonnegative for every simplex distribution `q`. -/
theorem oneHotCrossEntropy_nonneg {T : Type*} (tStar : T) (q : StdSimplex ℝ T) :
    0 ≤ oneHotCrossEntropy tStar q := by
  rw [oneHotCrossEntropy_apply, neg_nonneg]
  exact Real.log_nonpos (q.weights_nonneg tStar) (q.weights_apply_le_one tStar)

/-- Evaluating `oneHotCrossEntropy` at the matching one-hot point mass yields zero. -/
theorem oneHotCrossEntropy_single_self {T : Type*} (tStar : T) :
    oneHotCrossEntropy tStar (StdSimplex.single tStar) = 0 := by
  classical
  simp [oneHotCrossEntropy_apply]

/-- When `q` places positive mass on `tStar`, `oneHotCrossEntropy tStar q = 0` holds if and only
if `q = StdSimplex.single tStar`. -/
theorem oneHotCrossEntropy_eq_zero_iff {T : Type*} [Finite T] {tStar : T} {q : StdSimplex ℝ T}
    (hq : 0 < q.weights tStar) :
    oneHotCrossEntropy tStar q = 0 ↔ q = StdSimplex.single tStar := by
  classical
  cases nonempty_fintype T
  refine ⟨fun hce ↦ ?_, fun hq_eq ↦ by rw [hq_eq, oneHotCrossEntropy_single_self]⟩
  rw [oneHotCrossEntropy_apply, neg_eq_zero, Real.log_eq_zero] at hce
  have hq1 : q.weights tStar = 1 := by
    rcases hce with h0 | h1 | hm1 <;> linarith
  ext t
  by_cases ht : t = tStar
  · subst ht
    simp [hq1]
  · have htot := q.total_of_fintype
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ tStar), hq1] at htot
    have herase : ∑ s ∈ Finset.univ.erase tStar, q.weights s = 0 := by linarith
    have hnn : ∀ s ∈ Finset.univ.erase tStar, 0 ≤ q.weights s := fun s _ ↦ q.weights_nonneg s
    have hqt0 : q.weights t = 0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp herase t
      (Finset.mem_erase.mpr ⟨ht, Finset.mem_univ t⟩)
    simp [hqt0, StdSimplex.weights_single, Finsupp.single_eq_of_ne ht]

variable {T : Type*} [Fintype T]

/-- Realization of a probability simplex vector `q : StdSimplex ℝ T` as a probability mass
function `PMF T`. -/
@[nolint defsWithUnderscore]
noncomputable def simplexToPMF (q : StdSimplex ℝ T) : PMF T :=
  PMF.ofFintype (fun t ↦ ENNReal.ofReal (q.weights t)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun t _ ↦ q.weights_nonneg t), q.total_of_fintype,
      ENNReal.ofReal_one])

lemma simplexToPMF_def (q : StdSimplex ℝ T) :
    simplexToPMF q = PMF.ofFintype (fun t ↦ ENNReal.ofReal (q.weights t)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun t _ ↦ q.weights_nonneg t), q.total_of_fintype,
        ENNReal.ofReal_one]) := by
  rfl

@[simp, grind =]
theorem simplexToPMF_apply (q : StdSimplex ℝ T) (t : T) :
    simplexToPMF q t = ENNReal.ofReal (q.weights t) := by
  simp [simplexToPMF_def]

theorem toReal_simplexToPMF_apply (q : StdSimplex ℝ T) (t : T) :
    (simplexToPMF q t).toReal = q.weights t := by
  rw [simplexToPMF_apply, ENNReal.toReal_ofReal (q.weights_nonneg t)]

/-- `simplexToPMF` maps the one-hot simplex point mass `StdSimplex.single tStar` to
`PMF.pure tStar`. -/
@[simp]
theorem simplexToPMF_single (tStar : T) :
    simplexToPMF (StdSimplex.single tStar) = PMF.pure tStar := by
  classical
  ext t
  by_cases ht : t = tStar
  · subst ht; simp
  · simp [ht, StdSimplex.weights_single, Finsupp.single_eq_of_ne ht]

/-- When `0 < q.weights tStar`, extended-real `PMF` cross-entropy `pmfCrossEntropy (PMF.pure tStar)
(simplexToPMF q)` coincides with `ENNReal.ofReal (oneHotCrossEntropy tStar q)`. -/
theorem pmfCrossEntropy_pure_simplexToPMF_eq_ofReal {tStar : T} {q : StdSimplex ℝ T}
    (hq : 0 < q.weights tStar) :
    pmfCrossEntropy (PMF.pure tStar) (simplexToPMF q) =
      ENNReal.ofReal (oneHotCrossEntropy tStar q) := by
  have hne0 : simplexToPMF q tStar ≠ 0 := by
    rw [simplexToPMF_apply]
    exact (ENNReal.ofReal_pos.mpr hq).ne'
  rw [pmfCrossEntropy_pure_left,
    ENNReal.log_pos_real hne0 ((simplexToPMF q).apply_ne_top tStar),
    toReal_simplexToPMF_apply, ← EReal.coe_neg, EReal.real_coe_toENNReal,
    oneHotCrossEntropy_apply]

/-- When `q.weights tStar = 0`, extended-real `pmfCrossEntropy (PMF.pure tStar) (simplexToPMF q)`
evaluates to `∞`. -/
theorem pmfCrossEntropy_pure_simplexToPMF_eq_top_of_eq_zero {tStar : T} {q : StdSimplex ℝ T}
    (hq : q.weights tStar = 0) :
    pmfCrossEntropy (PMF.pure tStar) (simplexToPMF q) = ∞ := by
  rw [pmfCrossEntropy_pure_left, simplexToPMF_apply, hq, ENNReal.ofReal_zero,
    ENNReal.log_zero, EReal.neg_bot, EReal.toENNReal_top]

/-- On any discrete measurable space structure on `T`, the measure-theoretic KL divergence from a
Dirac point mass `(PMF.pure tStar).toMeasure` to `(simplexToPMF q).toMeasure` equals
`pmfCrossEntropy (PMF.pure tStar) (simplexToPMF q)`. -/
theorem klDiv_pure_simplexToPMF_eq_pmfCrossEntropy [MeasurableSpace T] [MeasurableSingletonClass T]
    (tStar : T) (q : StdSimplex ℝ T) :
    klDiv (PMF.pure tStar).toMeasure (simplexToPMF q).toMeasure =
      pmfCrossEntropy (PMF.pure tStar) (simplexToPMF q) := by
  rw [pmfCrossEntropy_eq_pmfShannonEntropy_add_klDiv,
    pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal, pmfShannonEntropyReal_pure,
    ENNReal.ofReal_zero, zero_add]

/-- When `0 < q.weights tStar`, measure-theoretic KL divergence from `(PMF.pure tStar).toMeasure`
to `(simplexToPMF q).toMeasure` equals `ENNReal.ofReal (oneHotCrossEntropy tStar q)`. -/
theorem klDiv_pure_simplexToPMF_eq_ofReal_oneHotCrossEntropy [MeasurableSpace T]
    [MeasurableSingletonClass T] {tStar : T} {q : StdSimplex ℝ T} (hq : 0 < q.weights tStar) :
    klDiv (PMF.pure tStar).toMeasure (simplexToPMF q).toMeasure =
      ENNReal.ofReal (oneHotCrossEntropy tStar q) := by
  rw [klDiv_pure_simplexToPMF_eq_pmfCrossEntropy, pmfCrossEntropy_pure_simplexToPMF_eq_ofReal hq]

/-- When `0 < q.weights tStar`, discrete KL divergence `discreteKLDiv` from the one-hot simplex
point mass `StdSimplex.single tStar` to `q` reduces to `oneHotCrossEntropy tStar q`. -/
theorem discreteKLDiv_single_eq_oneHotCrossEntropy {tStar : T} {q : StdSimplex ℝ T}
    (_hq : 0 < q.weights tStar) :
    discreteKLDiv (StdSimplex.single tStar).weights q.weights = oneHotCrossEntropy tStar q := by
  classical
  rw [discreteKLDiv_eq_sum,
    Finset.sum_eq_single tStar (fun t _ ht ↦ by simp [ht]) (by simp)]
  simp [oneHotCrossEntropy_apply]

end SimplexPMFAndCrossEntropy

/-! ### Classification-based cross-entropy upper bound on regret -/

section ClassificationRegretBound

private lemma weights_eq_one_of_subsingleton {T : Type*} [Subsingleton T] (q : StdSimplex ℝ T)
    (t : T) : q.weights t = 1 := by
  have htot := q.total
  rwa [Finsupp.sum_eq_single t (fun s _ hs ↦ (hs (Subsingleton.elim s t)).elim) (by simp)] at htot

variable {Ω X T : Type*} [Fintype T]

/-- Under `IsSimplexL1Lipschitz Yx L`, the utility gap between a one-hot point mass
`StdSimplex.single tStar` and `q` is bounded in magnitude by `L * simplexL1Dist`. -/
theorem abs_simplexUtility_single_sub_le {Yx : T → ℝ} {L : ℝ} (hLip : IsSimplexL1Lipschitz Yx L)
    (tStar : T) (q : StdSimplex ℝ T) :
    |simplexUtility Yx (StdSimplex.single tStar) - simplexUtility Yx q| ≤
      L * simplexL1Dist (StdSimplex.single tStar) q :=
  isSimplexL1Lipschitz_iff.mp hLip (StdSimplex.single tStar) q

/-- Per-query Lipschitz regret bound: if `Y x` is `L`-Lipschitz over `StdSimplex ℝ T` and `tStar`
is an optimal treatment for `Y x`, then
`optimalUtility Y x - simplexUtility (Y x) q ≤ L * simplexL1Dist (StdSimplex.single tStar) q`. -/
theorem optimalUtility_sub_simplexUtility_le_l1Dist [Nonempty T] {Y : X → T → ℝ} {x : X} {L : ℝ}
    {tStar : T} (hLip : IsSimplexL1Lipschitz (Y x) L) (htStar : IsOptimalTreatment Y x tStar)
    (q : StdSimplex ℝ T) :
    optimalUtility Y x - simplexUtility (Y x) q ≤
      L * simplexL1Dist (StdSimplex.single tStar) q := by
  rw [← isOptimalTreatment_iff_eq_optimalUtility.mp htStar, ← simplexUtility_single (Y x) tStar]
  exact (le_abs_self _).trans (abs_simplexUtility_single_sub_le hLip tStar q)

private lemma etvDist_pure_simplexToPMF [MeasurableSpace T] [MeasurableSingletonClass T]
    (tStar : T) (q : StdSimplex ℝ T) :
    etvDist (PMF.pure tStar).toMeasure (simplexToPMF q).toMeasure =
      ENNReal.ofReal (simplexL1Dist (StdSimplex.single tStar) q) := by
  rw [PMF.toMeasure_pure, etvDist_dirac_left,
    (simplexToPMF q).toMeasure_apply_singleton tStar (measurableSet_singleton tStar),
    simplexToPMF_apply, simplexL1Dist_single_left,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_ofNat,
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (q.weights_nonneg tStar)]

private lemma ofReal_simplexL1Dist_sq_le_two_mul_pmfCrossEntropy_aux [MeasurableSpace T]
    [MeasurableSingletonClass T] (tStar : T) (q : StdSimplex ℝ T) :
    ENNReal.ofReal (simplexL1Dist (StdSimplex.single tStar) q) ^ 2 ≤
      2 * pmfCrossEntropy (PMF.pure tStar) (simplexToPMF q) := by
  rw [← etvDist_pure_simplexToPMF, ← klDiv_pure_simplexToPMF_eq_pmfCrossEntropy]
  exact TauCeti.etvDist_sq_le_two_mul_klDiv

/-- Unconditional extended-real Pinsker cross-entropy bound on `StdSimplex ℝ T`:
`ENNReal.ofReal (simplexL1Dist (StdSimplex.single tStar) q) ≤
(2 * pmfCrossEntropy (PMF.pure tStar) (simplexToPMF q)) ^ (1 / 2 : ℝ)`. -/
theorem ofReal_simplexL1Dist_single_le_pmfCrossEntropy (tStar : T) (q : StdSimplex ℝ T) :
    ENNReal.ofReal (simplexL1Dist (StdSimplex.single tStar) q) ≤
      (2 * pmfCrossEntropy (PMF.pure tStar) (simplexToPMF q)) ^ (1 / 2 : ℝ) := by
  have hsq : ENNReal.ofReal (simplexL1Dist (StdSimplex.single tStar) q) ^ 2 ≤
      2 * pmfCrossEntropy (PMF.pure tStar) (simplexToPMF q) :=
    @ofReal_simplexL1Dist_sq_le_two_mul_pmfCrossEntropy_aux T _ ⊤
      (@MeasurableSingletonClass.mk T ⊤ fun _ ↦ trivial) tStar q
  have hrpow := ENNReal.rpow_le_rpow hsq (show (0 : ℝ) ≤ 1 / 2 by positivity)
  have hexp : ((2 : ℕ) : ℝ) * (1 / 2) = 1 := by norm_num
  rwa [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, hexp, ENNReal.rpow_one] at hrpow

/-- Real-valued Pinsker and cross-entropy bound on `StdSimplex ℝ T`: when `0 < q.weights tStar`,
$\|e_{t^*} - q\|_1 \le \sqrt{2 \cdot \mathrm{CE}(t^*, q)}$. -/
theorem simplexL1Dist_single_le_sqrt_two_mul_oneHotCrossEntropy {tStar : T}
    {q : StdSimplex ℝ T} (hq : 0 < q.weights tStar) :
    simplexL1Dist (StdSimplex.single tStar) q ≤ √(2 * oneHotCrossEntropy tStar q) := by
  have hsq : ENNReal.ofReal (simplexL1Dist (StdSimplex.single tStar) q) ^ 2 ≤
      2 * pmfCrossEntropy (PMF.pure tStar) (simplexToPMF q) :=
    @ofReal_simplexL1Dist_sq_le_two_mul_pmfCrossEntropy_aux T _ ⊤
      (@MeasurableSingletonClass.mk T ⊤ fun _ ↦ trivial) tStar q
  rw [pmfCrossEntropy_pure_simplexToPMF_eq_ofReal hq, sq,
    ← ENNReal.ofReal_mul (simplexL1Dist_nonneg _ _), ← sq,
    ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by positivity)] at hsq
  exact Real.le_sqrt_of_sq_le ((ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (by positivity) (oneHotCrossEntropy_nonneg tStar q))).mp hsq)

/-- Single-query classification-based cross-entropy regret bound: when `Y x` is `L`-Lipschitz over
`StdSimplex ℝ T`, `tStar` is optimal for `Y x`, and `0 < q.weights tStar`,
`optimalUtility Y x - simplexUtility (Y x) q ≤ L * √(2 * oneHotCrossEntropy tStar q)`. -/
theorem optimalUtility_sub_simplexUtility_le_crossEntropy [Nonempty T] {Y : X → T → ℝ} {x : X}
    {L : ℝ} {tStar : T} {q : StdSimplex ℝ T} (hLip : IsSimplexL1Lipschitz (Y x) L)
    (htStar : IsOptimalTreatment Y x tStar) (hq : 0 < q.weights tStar) :
    optimalUtility Y x - simplexUtility (Y x) q ≤ L * √(2 * oneHotCrossEntropy tStar q) := by
  rcases subsingleton_or_nontrivial T with hSub | hNontriv
  · have hq1 : q.weights tStar = 1 := weights_eq_one_of_subsingleton q tStar
    have hsim : simplexUtility (Y x) q = optimalUtility Y x := by
      rw [simplexUtility_apply,
        Finset.sum_eq_single tStar (fun s _ hs ↦ (hs (Subsingleton.elim s tStar)).elim) (by simp),
        hq1, one_mul, isOptimalTreatment_iff_eq_optimalUtility.mp htStar]
    rw [hsim, sub_self, oneHotCrossEntropy_apply, hq1, Real.log_one, neg_zero, mul_zero,
      Real.sqrt_zero, mul_zero]
  · exact (optimalUtility_sub_simplexUtility_le_l1Dist hLip htStar q).trans
      (mul_le_mul_of_nonneg_left (simplexL1Dist_single_le_sqrt_two_mul_oneHotCrossEntropy hq)
        hLip.nonneg)

/-- **Classification-based cross-entropy upper bound on empirical regret**: if `Y (x i)` is
`L`-Lipschitz over `StdSimplex ℝ T` with respect to the $\ell_1$ norm, `tStar i` is an optimal
treatment for `x i`, and `(f (x i)).weights (tStar i) > 0` for all `i`, then
$$\mathrm{Regret}(f) \le
  L \cdot \frac{1}{n} \sum_{i=1}^n \sqrt{2 \cdot \mathrm{CE}(t_i^*, f(x_i))}.$$ -/
theorem stochasticEmpiricalRegret_le_crossEntropy_bound [Nonempty T] {n : ℕ} {x : Fin n → X}
    {Y : X → T → ℝ} {L : ℝ} {f : X → StdSimplex ℝ T} {tStar : Fin n → T}
    (hLip : ∀ i, IsSimplexL1Lipschitz (Y (x i)) L)
    (htStar : ∀ i, IsOptimalTreatment Y (x i) (tStar i))
    (hpos : ∀ i, 0 < (f (x i)).weights (tStar i)) :
    stochasticEmpiricalRegret x Y f ≤
      L * ((n : ℝ)⁻¹ * ∑ i : Fin n, √(2 * oneHotCrossEntropy (tStar i) (f (x i)))) := by
  rw [stochasticEmpiricalRegret_def, ← mul_left_comm (n : ℝ)⁻¹ L]
  refine mul_le_mul_of_nonneg_left ?_ (show (0 : ℝ) ≤ (n : ℝ)⁻¹ by positivity)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦
    optimalUtility_sub_simplexUtility_le_crossEntropy (hLip i) (htStar i) (hpos i)

/-- **Unconditional extended-real cross-entropy upper bound on empirical regret**: without
requiring `(f (x i)).weights (tStar i) > 0`, in `ℝ≥0∞` where `pmfCrossEntropy = ∞` at zero
assigned optimal probability, empirical stochastic regret satisfies the cross-entropy bound. -/
theorem ofReal_stochasticEmpiricalRegret_le_pmfCrossEntropy_bound [Nonempty T] {n : ℕ}
    {x : Fin n → X} {Y : X → T → ℝ} {L : ℝ} {f : X → StdSimplex ℝ T} {tStar : Fin n → T}
    (hLip : ∀ i, IsSimplexL1Lipschitz (Y (x i)) L)
    (htStar : ∀ i, IsOptimalTreatment Y (x i) (tStar i)) :
    ENNReal.ofReal (stochasticEmpiricalRegret x Y f) ≤
      ENNReal.ofReal L *
        ((n : ℝ≥0∞)⁻¹ *
          ∑ i : Fin n,
            (2 * pmfCrossEntropy (PMF.pure (tStar i)) (simplexToPMF (f (x i)))) ^
              (1 / 2 : ℝ)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [stochasticEmpiricalRegret_def]
  rcases subsingleton_or_nontrivial T with hSub | hNontriv
  · have hzero : stochasticEmpiricalRegret x Y f = 0 := by
      rw [stochasticEmpiricalRegret_def]
      have hsum : ∑ i : Fin n, (optimalUtility Y (x i) - simplexUtility (Y (x i)) (f (x i))) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          have hq1 : (f (x i)).weights (tStar i) = 1 :=
            weights_eq_one_of_subsingleton (f (x i)) (tStar i)
          rw [simplexUtility_apply,
            Finset.sum_eq_single (tStar i)
              (fun s _ hs ↦ (hs (Subsingleton.elim s (tStar i))).elim) (by simp),
            hq1, one_mul, isOptimalTreatment_iff_eq_optimalUtility.mp (htStar i), sub_self]
      rw [hsum, mul_zero]
    simp [hzero]
  · have hL : 0 ≤ L := (hLip ⟨0, hn⟩).nonneg
    have hnn : ∀ i : Fin n, 0 ≤ optimalUtility Y (x i) - simplexUtility (Y (x i)) (f (x i)) :=
      fun i ↦ sub_nonneg.mpr (simplexUtility_le_optimalUtility Y (x i) (f (x i)))
    rw [stochasticEmpiricalRegret_def, ENNReal.ofReal_mul (show (0 : ℝ) ≤ (n : ℝ)⁻¹ by positivity),
      ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr hn), ENNReal.ofReal_natCast,
      ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hnn i), ← mul_left_comm ((n : ℝ≥0∞)⁻¹)]
    gcongr
    rw [Finset.mul_sum]
    gcongr with i
    calc
      ENNReal.ofReal (optimalUtility Y (x i) - simplexUtility (Y (x i)) (f (x i)))
        ≤ ENNReal.ofReal (L * simplexL1Dist (StdSimplex.single (tStar i)) (f (x i))) :=
          ENNReal.ofReal_le_ofReal
            (optimalUtility_sub_simplexUtility_le_l1Dist (hLip i) (htStar i) (f (x i)))
      _ = ENNReal.ofReal L *
            ENNReal.ofReal (simplexL1Dist (StdSimplex.single (tStar i)) (f (x i))) :=
          ENNReal.ofReal_mul hL
      _ ≤ ENNReal.ofReal L *
            (2 * pmfCrossEntropy (PMF.pure (tStar i)) (simplexToPMF (f (x i)))) ^ (1 / 2 : ℝ) := by
          gcongr
          exact ofReal_simplexL1Dist_single_le_pmfCrossEntropy (tStar i) (f (x i))

/-- Equivalence between `softmaxSurrogateRegret τ x Y g` and `stochasticEmpiricalRegret` applied
to the temperature-scaled softmax policy `fun q ↦ tempSoftmax τ (g q)`. -/
theorem softmaxSurrogateRegret_eq_stochasticEmpiricalRegret [Nonempty T] (τ : ℝ) {n : ℕ}
    (x : Fin n → X) (Y : X → T → ℝ) (g : X → T → ℝ) :
    softmaxSurrogateRegret τ x Y g =
      stochasticEmpiricalRegret x Y (fun q ↦ tempSoftmax τ (g q)) := by
  rw [softmaxSurrogateRegret_def, stochasticEmpiricalRegret_def]
  simp_rw [simplexUtility_apply]

/-- Specialization of the cross-entropy regret bound to temperature-scaled softmax policies
`tempSoftmax τ (g x)`, requiring no separate positivity hypothesis since softmax probabilities are
strictly positive everywhere. -/
theorem softmaxSurrogateRegret_le_crossEntropy_bound [Nonempty T] (τ : ℝ) {n : ℕ} {x : Fin n → X}
    {Y : X → T → ℝ} {L : ℝ} (g : X → T → ℝ) {tStar : Fin n → T}
    (hLip : ∀ i, IsSimplexL1Lipschitz (Y (x i)) L)
    (htStar : ∀ i, IsOptimalTreatment Y (x i) (tStar i)) :
    softmaxSurrogateRegret τ x Y g ≤
      L * ((n : ℝ)⁻¹ * ∑ i : Fin n,
        √(2 * oneHotCrossEntropy (tStar i) (tempSoftmax τ (g (x i))))) := by
  rw [softmaxSurrogateRegret_eq_stochasticEmpiricalRegret]
  exact stochasticEmpiricalRegret_le_crossEntropy_bound hLip htStar
    fun i ↦ tempSoftmax_pos τ (g (x i)) (tStar i)

/-- Population decision-making regret $\mathbb{E}_X[\max_t Y_X(t) - Y_X(f(X))]$ of a stochastic
routing policy `f : X → StdSimplex ℝ T`. -/
@[nolint defsWithUnderscore]
noncomputable def populationStochasticRegret [Nonempty T] [MeasurableSpace Ω] (μ : Measure Ω)
    (X_rv : Ω → X) (Y : X → T → ℝ) (f : X → StdSimplex ℝ T) : ℝ :=
  ∫ ω, (optimalUtility Y (X_rv ω) - simplexUtility (Y (X_rv ω)) (f (X_rv ω))) ∂μ

lemma populationStochasticRegret_def [Nonempty T] [MeasurableSpace Ω] (μ : Measure Ω)
    (X_rv : Ω → X) (Y : X → T → ℝ) (f : X → StdSimplex ℝ T) :
    populationStochasticRegret μ X_rv Y f =
      ∫ ω, (optimalUtility Y (X_rv ω) - simplexUtility (Y (X_rv ω)) (f (X_rv ω))) ∂μ := by
  rfl

/-- Population stochastic regret is always nonnegative. -/
theorem populationStochasticRegret_nonneg [Nonempty T] [MeasurableSpace Ω] (μ : Measure Ω)
    (X_rv : Ω → X) (Y : X → T → ℝ) (f : X → StdSimplex ℝ T) :
    0 ≤ populationStochasticRegret μ X_rv Y f := by
  rw [populationStochasticRegret_def]
  exact integral_nonneg fun ω ↦
    sub_nonneg.mpr (simplexUtility_le_optimalUtility Y (X_rv ω) (f (X_rv ω)))

/-- Population-level cross-entropy regret bound: if `Y x` is `L`-Lipschitz over `StdSimplex ℝ T`,
`tStar x` is optimal for `Y x`, `0 < (f x).weights (tStar x)`, the regret integrand is
`μ`-a.e. strongly measurable, and the root-cross-entropy envelope is `μ`-integrable, then
`populationStochasticRegret μ X_rv Y f ≤ L * ∫ ω, √(2 * oneHotCrossEntropy ...) ∂μ`. -/
theorem populationStochasticRegret_le_crossEntropy_bound [Nonempty T] [MeasurableSpace Ω]
    {μ : Measure Ω} {X_rv : Ω → X} {Y : X → T → ℝ} {L : ℝ} {f : X → StdSimplex ℝ T}
    {tStar : X → T} (hLip : ∀ x, IsSimplexL1Lipschitz (Y x) L)
    (htStar : ∀ x, IsOptimalTreatment Y x (tStar x))
    (hpos : ∀ x, 0 < (f x).weights (tStar x))
    (hRegMeas : AEStronglyMeasurable
      (fun ω ↦ optimalUtility Y (X_rv ω) - simplexUtility (Y (X_rv ω)) (f (X_rv ω))) μ)
    (hInt : Integrable (fun ω ↦ √(2 * oneHotCrossEntropy (tStar (X_rv ω)) (f (X_rv ω)))) μ) :
    populationStochasticRegret μ X_rv Y f ≤
      L * ∫ ω, √(2 * oneHotCrossEntropy (tStar (X_rv ω)) (f (X_rv ω))) ∂μ := by
  rw [populationStochasticRegret_def, ← integral_const_mul]
  rcases isEmpty_or_nonempty Ω with hEmpty | hNonempty
  · have hμ : μ = 0 := Subsingleton.elim _ _
    simp [hμ]
  rcases subsingleton_or_nontrivial T with hSub | hNontriv
  · have hzero : ∀ ω, optimalUtility Y (X_rv ω) - simplexUtility (Y (X_rv ω)) (f (X_rv ω)) = 0 :=
      fun ω ↦ by
        have hq1 : (f (X_rv ω)).weights (tStar (X_rv ω)) = 1 :=
          weights_eq_one_of_subsingleton (f (X_rv ω)) (tStar (X_rv ω))
        rw [simplexUtility_apply,
          Finset.sum_eq_single (tStar (X_rv ω))
            (fun s _ hs ↦ (hs (Subsingleton.elim s (tStar (X_rv ω)))).elim) (by simp),
          hq1, one_mul, isOptimalTreatment_iff_eq_optimalUtility.mp (htStar (X_rv ω)), sub_self]
    have hq1_all : ∀ ω, √(2 * oneHotCrossEntropy (tStar (X_rv ω)) (f (X_rv ω))) = 0 := fun ω ↦ by
      have hq1 : (f (X_rv ω)).weights (tStar (X_rv ω)) = 1 :=
        weights_eq_one_of_subsingleton (f (X_rv ω)) (tStar (X_rv ω))
      simp [oneHotCrossEntropy_apply, hq1]
    simp_rw [hzero, hq1_all]
    simp
  · have hIntReg :
        Integrable (fun ω ↦ optimalUtility Y (X_rv ω) - simplexUtility (Y (X_rv ω)) (f (X_rv ω)))
          μ := by
      refine (hInt.const_mul L).mono' hRegMeas (Filter.Eventually.of_forall fun ω ↦ ?_)
      have hnn : 0 ≤ optimalUtility Y (X_rv ω) - simplexUtility (Y (X_rv ω)) (f (X_rv ω)) :=
        sub_nonneg.mpr (simplexUtility_le_optimalUtility Y (X_rv ω) (f (X_rv ω)))
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      exact optimalUtility_sub_simplexUtility_le_crossEntropy
        (hLip (X_rv ω)) (htStar (X_rv ω)) (hpos (X_rv ω))
    exact integral_mono hIntReg (hInt.const_mul L) fun ω ↦
      optimalUtility_sub_simplexUtility_le_crossEntropy
        (hLip (X_rv ω)) (htStar (X_rv ω)) (hpos (X_rv ω))

/-- Non-vacuity and joint satisfiability on a three-model (`Fin 3`), two-query (`Fin 2`) routing
instance: there exist utilities `Y`, Lipschitz constant `L > 0`, query-dependent uniquely optimal
treatments `tStar 0 ≠ tStar 1`, and a strictly positive stochastic routing policy `f` with strictly
positive empirical regret bounded above by the cross-entropy surrogate. -/
theorem exists_nontrivial_classificationBound_fin3 :
    ∃ (Y : Fin 2 → Fin 3 → ℝ) (L : ℝ) (f : Fin 2 → StdSimplex ℝ (Fin 3))
      (tStar : Fin 2 → Fin 3),
      0 < L ∧
      tStar 0 ≠ tStar 1 ∧
      (∀ i, IsSimplexL1Lipschitz (Y i) L) ∧
      (∀ i, IsUniqueOptimalTreatment Y i (tStar i)) ∧
      (∀ i t, 0 < (f i).weights t) ∧
      0 < stochasticEmpiricalRegret id Y f ∧
      stochasticEmpiricalRegret id Y f ≤
        L * ((2 : ℝ)⁻¹ * ∑ i : Fin 2, √(2 * oneHotCrossEntropy (tStar i) (f i))) := by
  let Y : Fin 2 → Fin 3 → ℝ :=
    fun i t ↦ if (i = 0 ∧ t = 0) ∨ (i = 1 ∧ t = 1) then 1 else 0
  let f : Fin 2 → StdSimplex ℝ (Fin 3) := fun _ ↦ tempSoftmax 1 (fun _ ↦ 0)
  let tStar : Fin 2 → Fin 3 := ![0, 1]
  have hLip : ∀ i : Fin 2, IsSimplexL1Lipschitz (Y i) 1 := by
    intro i
    rw [isSimplexL1Lipschitz_iff]
    intro p q
    have hmax : maxAbsUtility (Y i) ≤ 1 := by
      rw [maxAbsUtility_def]
      refine Finset.sup'_le Finset.univ_nonempty _ fun t _ ↦ ?_
      fin_cases i <;> fin_cases t <;> norm_num [Y]
    exact (isSimplexL1Lipschitz_iff.mp (isSimplexL1Lipschitz_maxAbsUtility (Y i)) p q).trans
      (mul_le_mul_of_nonneg_right hmax (simplexL1Dist_nonneg p q))
  have hUniq : ∀ i : Fin 2, IsUniqueOptimalTreatment Y i (tStar i) := by
    intro i
    rw [isUniqueOptimalTreatment_iff]
    intro t ht
    fin_cases i <;> fin_cases t <;> simp_all [Y, tStar]
  have hPos : ∀ (i : Fin 2) (t : Fin 3), 0 < (f i).weights t :=
    fun _ t ↦ tempSoftmax_pos 1 (fun _ ↦ 0) t
  have hRegPos : 0 < stochasticEmpiricalRegret id Y f := by
    have hopt0 : optimalUtility Y 0 = 1 :=
      (isOptimalTreatment_iff_eq_optimalUtility.mp (hUniq 0).isOptimalTreatment).symm.trans
        (by norm_num [Y, tStar])
    have hopt1 : optimalUtility Y 1 = 1 :=
      (isOptimalTreatment_iff_eq_optimalUtility.mp (hUniq 1).isOptimalTreatment).symm.trans
        (by norm_num [Y, tStar])
    have hsim0 : simplexUtility (Y 0) (f 0) = (3 : ℝ)⁻¹ := by
      rw [simplexUtility_apply, Fin.sum_univ_three]
      norm_num [f, Y]
    have hsim1 : simplexUtility (Y 1) (f 1) = (3 : ℝ)⁻¹ := by
      rw [simplexUtility_apply, Fin.sum_univ_three]
      norm_num [f, Y]
    rw [stochasticEmpiricalRegret_def, Fin.sum_univ_two]
    simp only [id_eq, hopt0, hopt1, hsim0, hsim1]
    norm_num
  refine ⟨Y, 1, f, tStar, zero_lt_one, by decide, hLip, hUniq, hPos, hRegPos, ?_⟩
  exact stochasticEmpiricalRegret_le_crossEntropy_bound hLip
    (fun i ↦ (hUniq i).isOptimalTreatment) (fun i ↦ hPos i (tStar i))

end ClassificationRegretBound

end Papers.arxiv_2505_16037
