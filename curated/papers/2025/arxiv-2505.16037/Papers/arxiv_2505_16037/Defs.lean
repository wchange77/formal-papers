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

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp

/-!
# Problem Formulation, Regret Objectives, Simplex Lipschitz Utilities, and Softmax Policies

Core definitions and basic API for cost-aware model routing, population and empirical
decision-making regret, simplex-extended utilities with $\ell_1$-Lipschitz continuity on the
probability simplex `Convexity.StdSimplex ℝ T`, and temperature-scaled softmax routing policies,
formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2505_16037.costAwareUtility`: cost-aware utility
  $y_x(t) = a_x(t) - \lambda c_x(t)$.
- `Papers.arxiv_2505_16037.optimalUtility`,
  `Papers.arxiv_2505_16037.IsOptimalTreatment`,
  `Papers.arxiv_2505_16037.IsUniqueOptimalTreatment`,
  `Papers.arxiv_2505_16037.optimalTreatment`: pointwise maximum utility, optimal and uniquely
  optimal treatment predicates, and canonical tie-broken optimal treatment selector.
- `Papers.arxiv_2505_16037.populationRegret`,
  `Papers.arxiv_2505_16037.empiricalRegret`: population and empirical decision-making regret
  for deterministic routing policies.
- `Papers.arxiv_2505_16037.simplexUtility`,
  `Papers.arxiv_2505_16037.simplexL1Dist`,
  `Papers.arxiv_2505_16037.IsSimplexL1Lipschitz`,
  `Papers.arxiv_2505_16037.maxAbsUtility`,
  `Papers.arxiv_2505_16037.isSimplexL1Lipschitz_maxAbsUtility`: linear extension of a utility
  vector to `Convexity.StdSimplex ℝ T`, $\ell_1$ distance via `PiLp 1`, $\ell_1$-Lipschitz
  continuity over the simplex, and validity of $L = \max_{t \in \mathcal{T}} |\hat{Y}_x(t)|$.
- `Papers.arxiv_2505_16037.stochasticEmpiricalRegret`,
  `Papers.arxiv_2505_16037.tempSoftmax`,
  `Papers.arxiv_2505_16037.softmaxSurrogateRegret`: empirical regret of stochastic policies,
  temperature-scaled softmax distribution in `Convexity.StdSimplex ℝ T`, and the softmax-weighted
  surrogate regret objective.

## Source correspondence

In `neurips_2024.tex` (`arXiv:2505.16037v1`):
- Section 2.1 (lines 187–196): `costAwareUtility`.
- Section 2.2, Equations (1)–(2) (lines 207–222): `optimalUtility`, `IsOptimalTreatment`,
  `populationRegret`, `populationRegret_eq_integral_sub`, `empiricalRegret`.
- Section 2.2, Definition 1 (lines 235–245): `simplexUtility`,
  `simplexL1Dist`, `IsSimplexL1Lipschitz`, `maxAbsUtility`,
  `isSimplexL1Lipschitz_maxAbsUtility`.
- Section 2.2.1 & Appendix A (lines 263–296, 793–796): `stochasticEmpiricalRegret`,
  `tempSoftmax`, `softmaxSurrogateRegret`, `tempSoftmax_le_iff`.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2505_16037

open Convexity MeasureTheory WithLp

/-! ### Cost-aware utility and optimal treatment selection -/

section UtilityAndOptimality

variable {X T : Type*}

/-- Cost-aware utility $y_x(t) = a_x(t) - \lambda c_x(t)$ combining response quality `a x t`
and execution cost `c x t` with cost-sensitivity parameter `lam`. -/
@[nolint defsWithUnderscore]
def costAwareUtility (a c : X → T → ℝ) (lam : ℝ) (x : X) (t : T) : ℝ :=
  a x t - lam * c x t

lemma costAwareUtility_def (a c : X → T → ℝ) (lam : ℝ) :
    costAwareUtility a c lam = fun x t ↦ a x t - lam * c x t := by
  rfl

@[simp, grind =]
lemma costAwareUtility_apply (a c : X → T → ℝ) (lam : ℝ) (x : X) (t : T) :
    costAwareUtility a c lam x t = a x t - lam * c x t := by
  rfl

/-- `IsOptimalTreatment Y x tStar` states that treatment `tStar` maximizes the utility `Y x`
over all candidate treatments `t : T`. -/
@[nolint defsWithUnderscore]
def IsOptimalTreatment (Y : X → T → ℝ) (x : X) (tStar : T) : Prop :=
  ∀ t : T, Y x t ≤ Y x tStar

lemma isOptimalTreatment_def (Y : X → T → ℝ) (x : X) (tStar : T) :
    IsOptimalTreatment Y x tStar = ∀ t : T, Y x t ≤ Y x tStar := by
  rfl

@[simp, grind =]
lemma isOptimalTreatment_iff {Y : X → T → ℝ} {x : X} {tStar : T} :
    IsOptimalTreatment Y x tStar ↔ ∀ t : T, Y x t ≤ Y x tStar := by
  rfl

/-- `IsUniqueOptimalTreatment Y x tStar` states that `tStar` strictly dominates every other
candidate treatment `t ≠ tStar` under `Y x`. -/
@[nolint defsWithUnderscore]
def IsUniqueOptimalTreatment (Y : X → T → ℝ) (x : X) (tStar : T) : Prop :=
  ∀ t : T, t ≠ tStar → Y x t < Y x tStar

lemma isUniqueOptimalTreatment_def (Y : X → T → ℝ) (x : X) (tStar : T) :
    IsUniqueOptimalTreatment Y x tStar = ∀ t : T, t ≠ tStar → Y x t < Y x tStar := by
  rfl

@[simp, grind =]
lemma isUniqueOptimalTreatment_iff {Y : X → T → ℝ} {x : X} {tStar : T} :
    IsUniqueOptimalTreatment Y x tStar ↔ ∀ t : T, t ≠ tStar → Y x t < Y x tStar := by
  rfl

/-- A uniquely optimal treatment is an optimal treatment. -/
theorem IsUniqueOptimalTreatment.isOptimalTreatment {Y : X → T → ℝ} {x : X} {tStar : T}
    (h : IsUniqueOptimalTreatment Y x tStar) : IsOptimalTreatment Y x tStar := by
  intro t
  by_cases ht : t = tStar
  · subst ht; exact le_rfl
  · exact (h t ht).le

/-- Two optimal treatments must coincide whenever one of them is uniquely optimal. -/
theorem IsUniqueOptimalTreatment.eq_of_isOptimalTreatment {Y : X → T → ℝ} {x : X} {tStar t : T}
    (huniq : IsUniqueOptimalTreatment Y x tStar) (hopt : IsOptimalTreatment Y x t) :
    t = tStar := by
  by_contra hne
  exact (huniq t hne).not_ge (hopt tStar)

/-- On a finite nonempty treatment pool, at least one optimal treatment exists for each query. -/
theorem exists_isOptimalTreatment [Finite T] [Nonempty T] (Y : X → T → ℝ) (x : X) :
    ∃ tStar : T, IsOptimalTreatment Y x tStar := by
  cases nonempty_fintype T
  obtain ⟨tStar, _, ht⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (Y x)
  refine ⟨tStar, fun t ↦ ?_⟩
  rw [← ht]
  exact Finset.le_sup' (Y x) (Finset.mem_univ t)

section FiniteNonempty

variable [Fintype T] [Nonempty T]

/-- Maximum utility $\max_{t \in \mathcal{T}} Y_x(t)$ achievable across the finite nonempty
treatment pool `T` on query `x`. -/
@[nolint defsWithUnderscore]
noncomputable def optimalUtility (Y : X → T → ℝ) (x : X) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (Y x)

lemma optimalUtility_def (Y : X → T → ℝ) :
    optimalUtility Y = fun x ↦ Finset.univ.sup' Finset.univ_nonempty (Y x) := by
  rfl

lemma optimalUtility_apply (Y : X → T → ℝ) (x : X) :
    optimalUtility Y x = Finset.univ.sup' Finset.univ_nonempty (Y x) := by
  rfl

/-- Every treatment's utility is bounded above by `optimalUtility Y x`. -/
theorem le_optimalUtility (Y : X → T → ℝ) (x : X) (t : T) :
    Y x t ≤ optimalUtility Y x :=
  Finset.le_sup' (Y x) (Finset.mem_univ t)

/-- A treatment is optimal if and only if its utility equals `optimalUtility Y x`. -/
theorem isOptimalTreatment_iff_eq_optimalUtility {Y : X → T → ℝ} {x : X} {tStar : T} :
    IsOptimalTreatment Y x tStar ↔ Y x tStar = optimalUtility Y x := by
  refine ⟨fun h ↦ le_antisymm (le_optimalUtility Y x tStar) ?_, fun h t ↦ ?_⟩
  · rw [optimalUtility_apply]
    exact Finset.sup'_le Finset.univ_nonempty (Y x) fun t _ ↦ h t
  · rw [h]
    exact le_optimalUtility Y x t

/-- The `Finset` of optimal treatments on `T` is nonempty. -/
theorem optimalTreatmentFinset_nonempty (Y : X → T → ℝ) (x : X) :
    ({t : T | Y x t = optimalUtility Y x}.toFinite.toFinset).Nonempty := by
  obtain ⟨tStar, hopt⟩ := exists_isOptimalTreatment Y x
  exact ⟨tStar, by simp [isOptimalTreatment_iff_eq_optimalUtility.mp hopt]⟩

/-- Canonical tie-broken optimal treatment $\min \arg\max_{t \in \mathcal{T}} Y_x(t)$ with
respect to a linear order on `T`. -/
@[nolint defsWithUnderscore]
noncomputable def optimalTreatment [LinearOrder T] (Y : X → T → ℝ) (x : X) : T :=
  ({t : T | Y x t = optimalUtility Y x}.toFinite.toFinset).min'
    (optimalTreatmentFinset_nonempty Y x)

lemma optimalTreatment_def [LinearOrder T] (Y : X → T → ℝ) (x : X) :
    optimalTreatment Y x =
      ({t : T | Y x t = optimalUtility Y x}.toFinite.toFinset).min'
        (optimalTreatmentFinset_nonempty Y x) := by
  rfl

/-- `optimalTreatment Y x` achieves `optimalUtility Y x`. -/
theorem utility_optimalTreatment [LinearOrder T] (Y : X → T → ℝ) (x : X) :
    Y x (optimalTreatment Y x) = optimalUtility Y x := by
  have hmem := Finset.min'_mem
    ({t : T | Y x t = optimalUtility Y x}.toFinite.toFinset)
    (optimalTreatmentFinset_nonempty Y x)
  simpa [optimalTreatment_def] using hmem

/-- `optimalTreatment Y x` is an optimal treatment for `Y x`. -/
theorem isOptimalTreatment_optimalTreatment [LinearOrder T] (Y : X → T → ℝ) (x : X) :
    IsOptimalTreatment Y x (optimalTreatment Y x) :=
  isOptimalTreatment_iff_eq_optimalUtility.mpr (utility_optimalTreatment Y x)

/-- `optimalTreatment Y x` is minimal under the linear order among all optimal treatments. -/
theorem optimalTreatment_le_of_isOptimalTreatment [LinearOrder T] {Y : X → T → ℝ} {x : X} {t : T}
    (ht : IsOptimalTreatment Y x t) :
    optimalTreatment Y x ≤ t := by
  rw [optimalTreatment_def]
  apply Finset.min'_le
  simp [isOptimalTreatment_iff_eq_optimalUtility.mp ht]

end FiniteNonempty

end UtilityAndOptimality

/-! ### Population and empirical decision-making regret -/

section Regret

variable {Ω X T : Type*} [Fintype T] [Nonempty T]

/-- Population decision-making regret
$\mathbb{E}_X[\max_{t \in \mathcal{T}} Y_X(t) - Y_X(f(X))]$ of a deterministic routing policy
`f : X → T` under measure `μ` and query random variable `X_rv : Ω → X`. -/
@[nolint defsWithUnderscore]
noncomputable def populationRegret [MeasurableSpace Ω] (μ : Measure Ω) (X_rv : Ω → X)
    (Y : X → T → ℝ) (f : X → T) : ℝ :=
  ∫ ω, (optimalUtility Y (X_rv ω) - Y (X_rv ω) (f (X_rv ω))) ∂μ

lemma populationRegret_def [MeasurableSpace Ω] (μ : Measure Ω) (X_rv : Ω → X)
    (Y : X → T → ℝ) (f : X → T) :
    populationRegret μ X_rv Y f =
      ∫ ω, (optimalUtility Y (X_rv ω) - Y (X_rv ω) (f (X_rv ω))) ∂μ := by
  rfl

/-- Population regret is always nonnegative. -/
theorem populationRegret_nonneg [MeasurableSpace Ω] (μ : Measure Ω) (X_rv : Ω → X)
    (Y : X → T → ℝ) (f : X → T) :
    0 ≤ populationRegret μ X_rv Y f := by
  rw [populationRegret_def]
  exact integral_nonneg fun ω ↦ sub_nonneg.mpr (le_optimalUtility Y (X_rv ω) (f (X_rv ω)))

/-- Linearity decomposition $\mathbb{E}[Y_X(t^*_X) - Y_X(f(X))] =
\mathbb{E}[Y_X(t^*_X)] - \mathbb{E}[Y_X(f(X))]$ for `populationRegret` when both terms are
integrable. -/
theorem populationRegret_eq_integral_sub [MeasurableSpace Ω] {μ : Measure Ω} {X_rv : Ω → X}
    {Y : X → T → ℝ} {f : X → T}
    (hOpt : Integrable (fun ω ↦ optimalUtility Y (X_rv ω)) μ)
    (hPol : Integrable (fun ω ↦ Y (X_rv ω) (f (X_rv ω))) μ) :
    populationRegret μ X_rv Y f =
      (∫ ω, optimalUtility Y (X_rv ω) ∂μ) - ∫ ω, Y (X_rv ω) (f (X_rv ω)) ∂μ := by
  rw [populationRegret_def]
  exact integral_sub hOpt hPol

/-- Empirical decision-making regret
$\frac{1}{n} \sum_{i=1}^n (\hat{Y}_{x_i}(t_i^*) - \hat{Y}_{x_i}(f(x_i)))$ of a deterministic
routing policy `f : X → T` over `n` sample queries `x : Fin n → X`. -/
@[nolint defsWithUnderscore]
noncomputable def empiricalRegret {n : ℕ} (x : Fin n → X) (Y : X → T → ℝ) (f : X → T) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, (optimalUtility Y (x i) - Y (x i) (f (x i)))

lemma empiricalRegret_def {n : ℕ} (x : Fin n → X) (Y : X → T → ℝ) (f : X → T) :
    empiricalRegret x Y f =
      (n : ℝ)⁻¹ * ∑ i : Fin n, (optimalUtility Y (x i) - Y (x i) (f (x i))) := by
  rfl

/-- Empirical regret of any deterministic policy is nonnegative. -/
theorem empiricalRegret_nonneg {n : ℕ} (x : Fin n → X) (Y : X → T → ℝ) (f : X → T) :
    0 ≤ empiricalRegret x Y f := by
  rw [empiricalRegret_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr (le_optimalUtility Y (x i) (f (x i))))

end Regret

/-! ### Simplex utility extension and $\ell_1$-Lipschitz continuity -/

section SimplexLipschitz

variable {X T : Type*} [Fintype T]

/-- Linear extension $\hat{Y}_x(p) := \sum_{t \in \mathcal{T}} p(t) \hat{Y}_x(t)$ of a scalar
utility vector `Yx : T → ℝ` to the probability simplex `StdSimplex ℝ T`. -/
@[nolint defsWithUnderscore]
def simplexUtility (Yx : T → ℝ) (p : StdSimplex ℝ T) : ℝ :=
  ∑ t : T, p.weights t * Yx t

lemma simplexUtility_def (Yx : T → ℝ) :
    simplexUtility Yx = fun p ↦ ∑ t : T, p.weights t * Yx t := by
  rfl

@[simp, grind =]
lemma simplexUtility_apply (Yx : T → ℝ) (p : StdSimplex ℝ T) :
    simplexUtility Yx p = ∑ t : T, p.weights t * Yx t := by
  rfl

/-- Evaluating `simplexUtility Yx` at the one-hot point mass `StdSimplex.single t` recovers
`Yx t`. -/
theorem simplexUtility_single (Yx : T → ℝ) (t : T) :
    simplexUtility Yx (StdSimplex.single t) = Yx t := by
  classical
  simp [simplexUtility_apply, Finsupp.single_apply]

/-- Adding a constant `c` to every treatment utility shifts `simplexUtility` by `c`. -/
theorem simplexUtility_add_const (Yx : T → ℝ) (c : ℝ) (p : StdSimplex ℝ T) :
    simplexUtility (fun t ↦ Yx t + c) p = simplexUtility Yx p + c := by
  simp_rw [simplexUtility_apply, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
    StdSimplex.total_of_fintype, one_mul]

/-- For every simplex distribution `p`, `simplexUtility Yx p` never exceeds `optimalUtility`. -/
theorem simplexUtility_le_optimalUtility [Nonempty T] (Y : X → T → ℝ) (x : X)
    (p : StdSimplex ℝ T) :
    simplexUtility (Y x) p ≤ optimalUtility Y x := by
  calc
    simplexUtility (Y x) p = ∑ t : T, p.weights t * Y x t := by
      rw [simplexUtility_apply]
    _ ≤ ∑ t : T, p.weights t * optimalUtility Y x := by
      refine Finset.sum_le_sum fun t _ ↦ ?_
      exact mul_le_mul_of_nonneg_left (le_optimalUtility Y x t) (p.weights_nonneg t)
    _ = optimalUtility Y x := by
      rw [← Finset.sum_mul, StdSimplex.total_of_fintype, one_mul]

/-- The $\ell_1$ distance $\|p - q\|_1 = \sum_{t \in \mathcal{T}} |p(t) - q(t)|$ between two
distributions `p, q : StdSimplex ℝ T`, realized via the canonical norm on `PiLp 1`. -/
@[nolint defsWithUnderscore]
noncomputable def simplexL1Dist (p q : StdSimplex ℝ T) : ℝ :=
  ‖toLp 1 (p.weights : T → ℝ) - toLp 1 (q.weights : T → ℝ)‖

lemma simplexL1Dist_def (p q : StdSimplex ℝ T) :
    simplexL1Dist p q = ‖toLp 1 (p.weights : T → ℝ) - toLp 1 (q.weights : T → ℝ)‖ := by
  rfl

/-- Coordinatewise sum formula $\|p - q\|_1 = \sum_{t \in \mathcal{T}} |p(t) - q(t)|$ for
`simplexL1Dist`. -/
@[simp, grind =]
theorem simplexL1Dist_eq_sum (p q : StdSimplex ℝ T) :
    simplexL1Dist p q = ∑ t : T, |p.weights t - q.weights t| := by
  rw [simplexL1Dist_def, PiLp.norm_eq_of_L1]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp [Real.norm_eq_abs]

theorem simplexL1Dist_self (p : StdSimplex ℝ T) :
    simplexL1Dist p p = 0 := by
  rw [simplexL1Dist_def, sub_self, norm_zero]

theorem simplexL1Dist_nonneg (p q : StdSimplex ℝ T) :
    0 ≤ simplexL1Dist p q := by
  rw [simplexL1Dist_def]
  exact norm_nonneg _

theorem simplexL1Dist_comm (p q : StdSimplex ℝ T) :
    simplexL1Dist p q = simplexL1Dist q p := by
  rw [simplexL1Dist_def, simplexL1Dist_def, norm_sub_rev]

/-- The $\ell_1$ distance from a one-hot point mass `StdSimplex.single tStar` to `q` equals
`2 * (1 - q.weights tStar)`. -/
theorem simplexL1Dist_single_left (tStar : T) (q : StdSimplex ℝ T) :
    simplexL1Dist (StdSimplex.single tStar) q = 2 * (1 - q.weights tStar) := by
  classical
  rw [simplexL1Dist_eq_sum]
  have hsplit : (∑ t : T, |(StdSimplex.single (R := ℝ) tStar).weights t - q.weights t|) =
      |(1 : ℝ) - q.weights tStar| +
        ∑ t ∈ Finset.univ.erase tStar, |q.weights t| := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ tStar)]
    congr 1
    · simp
    · refine Finset.sum_congr rfl fun t ht ↦ ?_
      rw [StdSimplex.weights_single, Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase ht),
        zero_sub, abs_neg]
  rw [hsplit, abs_of_nonneg (sub_nonneg.mpr (q.weights_apply_le_one tStar))]
  have herase : (∑ t ∈ Finset.univ.erase tStar, |q.weights t|) =
      1 - q.weights tStar := by
    have h1 : (∑ t ∈ Finset.univ.erase tStar, |q.weights t|) =
        ∑ t ∈ Finset.univ.erase tStar, q.weights t :=
      Finset.sum_congr rfl fun t _ ↦ abs_of_nonneg (q.weights_nonneg t)
    rw [h1]
    have htot := q.total_of_fintype
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ tStar)] at htot
    linarith
  linarith

/-- `IsSimplexL1Lipschitz Yx L` states that the simplex-extended utility `simplexUtility Yx` is
`L`-Lipschitz with respect to the $\ell_1$ norm over `StdSimplex ℝ T`:
$|\hat{Y}_x(p) - \hat{Y}_x(q)| \le L \cdot \|p - q\|_1$ for all
$p, q \in \Delta^{|\mathcal{T}|}$. -/
@[nolint defsWithUnderscore]
def IsSimplexL1Lipschitz (Yx : T → ℝ) (L : ℝ) : Prop :=
  ∀ p q : StdSimplex ℝ T, |simplexUtility Yx p - simplexUtility Yx q| ≤ L * simplexL1Dist p q

lemma isSimplexL1Lipschitz_def (Yx : T → ℝ) (L : ℝ) :
    IsSimplexL1Lipschitz Yx L =
      ∀ p q : StdSimplex ℝ T,
        |simplexUtility Yx p - simplexUtility Yx q| ≤ L * simplexL1Dist p q := by
  rfl

@[simp, grind =]
lemma isSimplexL1Lipschitz_iff {Yx : T → ℝ} {L : ℝ} :
    IsSimplexL1Lipschitz Yx L ↔
      ∀ p q : StdSimplex ℝ T,
        |simplexUtility Yx p - simplexUtility Yx q| ≤ L * simplexL1Dist p q := by
  rfl

/-- On a nontrivial treatment pool ($|\mathcal{T}| \ge 2$), any $\ell_1$-Lipschitz constant `L`
over the simplex must be nonnegative. -/
theorem IsSimplexL1Lipschitz.nonneg [Nontrivial T] {Yx : T → ℝ} {L : ℝ}
    (hL : IsSimplexL1Lipschitz Yx L) : 0 ≤ L := by
  classical
  obtain ⟨t₁, t₂, hne⟩ := exists_pair_ne T
  have h := hL (StdSimplex.single t₁) (StdSimplex.single t₂)
  rw [simplexL1Dist_single_left] at h
  have h0 : (StdSimplex.single (R := ℝ) t₂).weights t₁ = 0 := by
    rw [StdSimplex.weights_single, Finsupp.single_eq_of_ne hne]
  rw [h0] at h
  have hpos : 0 ≤ L * (2 * (1 - 0)) := (abs_nonneg _).trans h
  linarith

/-- Maximum absolute utility $\max_{t \in \mathcal{T}} |\hat{Y}_x(t)|$ over a finite nonempty
treatment pool `T`. -/
@[nolint defsWithUnderscore]
noncomputable def maxAbsUtility [Nonempty T] (Yx : T → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun t ↦ |Yx t|)

lemma maxAbsUtility_def [Nonempty T] (Yx : T → ℝ) :
    maxAbsUtility Yx = Finset.univ.sup' Finset.univ_nonempty (fun t ↦ |Yx t|) := by
  rfl

theorem maxAbsUtility_nonneg [Nonempty T] (Yx : T → ℝ) :
    0 ≤ maxAbsUtility Yx := by
  rw [maxAbsUtility_def]
  obtain ⟨t₀⟩ := ‹Nonempty T›
  exact (abs_nonneg (Yx t₀)).trans (Finset.le_sup' (fun t ↦ |Yx t|) (Finset.mem_univ t₀))

theorem abs_le_maxAbsUtility [Nonempty T] (Yx : T → ℝ) (t : T) :
    |Yx t| ≤ maxAbsUtility Yx := by
  rw [maxAbsUtility_def]
  exact Finset.le_sup' (fun s ↦ |Yx s|) (Finset.mem_univ t)

/-- Every scalar utility vector `Yx : T → ℝ` on a finite nonempty treatment pool is
`maxAbsUtility Yx`-Lipschitz over `StdSimplex ℝ T` with respect to the $\ell_1$ norm. -/
theorem isSimplexL1Lipschitz_maxAbsUtility [Nonempty T] (Yx : T → ℝ) :
    IsSimplexL1Lipschitz Yx (maxAbsUtility Yx) := by
  intro p q
  rw [simplexUtility_apply, simplexUtility_apply, ← Finset.sum_sub_distrib, simplexL1Dist_eq_sum,
    Finset.mul_sum]
  calc
    |∑ t : T, (p.weights t * Yx t - q.weights t * Yx t)|
      ≤ ∑ t : T, |p.weights t * Yx t - q.weights t * Yx t| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ t : T, |p.weights t - q.weights t| * |Yx t| := by
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [← sub_mul, abs_mul]
    _ ≤ ∑ t : T, maxAbsUtility Yx * |p.weights t - q.weights t| := by
      refine Finset.sum_le_sum fun t _ ↦ ?_
      rw [mul_comm (maxAbsUtility Yx)]
      exact mul_le_mul_of_nonneg_left (abs_le_maxAbsUtility Yx t) (abs_nonneg _)

/-- Empirical regret of a stochastic routing policy `f : X → StdSimplex ℝ T` over `n` sample
queries `x : Fin n → X`. -/
@[nolint defsWithUnderscore]
noncomputable def stochasticEmpiricalRegret [Nonempty T] {n : ℕ} (x : Fin n → X) (Y : X → T → ℝ)
    (f : X → StdSimplex ℝ T) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, (optimalUtility Y (x i) - simplexUtility (Y (x i)) (f (x i)))

lemma stochasticEmpiricalRegret_def [Nonempty T] {n : ℕ} (x : Fin n → X) (Y : X → T → ℝ)
    (f : X → StdSimplex ℝ T) :
    stochasticEmpiricalRegret x Y f =
      (n : ℝ)⁻¹ * ∑ i : Fin n, (optimalUtility Y (x i) - simplexUtility (Y (x i)) (f (x i))) := by
  rfl

/-- Rewriting `stochasticEmpiricalRegret` in terms of one-hot optimal distributions
`StdSimplex.single (tStar i)` for any optimal treatment profile `tStar`. -/
theorem stochasticEmpiricalRegret_eq_sum_single [Nonempty T] {n : ℕ} (x : Fin n → X)
    (Y : X → T → ℝ) (f : X → StdSimplex ℝ T) {tStar : Fin n → T}
    (htStar : ∀ i, IsOptimalTreatment Y (x i) (tStar i)) :
    stochasticEmpiricalRegret x Y f =
      (n : ℝ)⁻¹ * ∑ i : Fin n,
        (simplexUtility (Y (x i)) (StdSimplex.single (tStar i)) -
          simplexUtility (Y (x i)) (f (x i))) := by
  rw [stochasticEmpiricalRegret_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [simplexUtility_single, isOptimalTreatment_iff_eq_optimalUtility.mp (htStar i)]

/-- Empirical regret of any stochastic policy is nonnegative. -/
theorem stochasticEmpiricalRegret_nonneg [Nonempty T] {n : ℕ} (x : Fin n → X) (Y : X → T → ℝ)
    (f : X → StdSimplex ℝ T) :
    0 ≤ stochasticEmpiricalRegret x Y f := by
  rw [stochasticEmpiricalRegret_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun i _ ↦
      sub_nonneg.mpr (simplexUtility_le_optimalUtility Y (x i) (f (x i))))

end SimplexLipschitz

/-! ### Temperature-scaled softmax policy and softmax-weighted surrogate regret -/

section TemperatureSoftmax

variable {X T : Type*} [Fintype T] [Nonempty T]

/-- Temperature-scaled softmax distribution $\mathrm{softmax}_\tau(z) \in \Delta^{|\mathcal{T}|}$
with temperature `τ`, defined via `Finset.univ.softmax (fun t ↦ z t / τ)` and bundled in
`StdSimplex ℝ T`. -/
@[nolint defsWithUnderscore]
noncomputable def tempSoftmax (τ : ℝ) (z : T → ℝ) : StdSimplex ℝ T where
  weights := Finsupp.equivFunOnFinite.symm (Finset.univ.softmax fun t ↦ z t / τ)
  nonneg t := by
    change 0 ≤ Finset.univ.softmax (fun s ↦ z s / τ) t
    exact Finset.softmax_nonneg Finset.univ (fun s ↦ z s / τ) t
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    change ∑ t ∈ Finset.univ, Finset.univ.softmax (fun s ↦ z s / τ) t = 1
    exact Finset.sum_softmax Finset.univ_nonempty (fun s ↦ z s / τ)

lemma tempSoftmax_weights_apply (τ : ℝ) (z : T → ℝ) (t : T) :
    (tempSoftmax τ z).weights t = Finset.univ.softmax (fun s ↦ z s / τ) t := by
  rfl

/-- Explicit exponential-ratio evaluation of `(tempSoftmax τ z).weights t`. -/
@[simp, grind =]
theorem tempSoftmax_apply (τ : ℝ) (z : T → ℝ) (t : T) :
    (tempSoftmax τ z).weights t =
      Real.exp (z t / τ) / ∑ s : T, Real.exp (z s / τ) := by
  rfl

/-- Every coordinate of `tempSoftmax τ z` is strictly positive. -/
theorem tempSoftmax_pos (τ : ℝ) (z : T → ℝ) (t : T) :
    0 < (tempSoftmax τ z).weights t := by
  rw [tempSoftmax_weights_apply]
  exact Finset.softmax_pos Finset.univ_nonempty (fun s ↦ z s / τ) t

/-- At a uniform logit vector `fun _ ↦ c`, `tempSoftmax τ` places equal weight `(|T|)⁻¹` on each
treatment. -/
theorem tempSoftmax_const (τ c : ℝ) (t : T) :
    (tempSoftmax τ (fun _ : T ↦ c)).weights t = (Fintype.card T : ℝ)⁻¹ := by
  rw [tempSoftmax_weights_apply]
  simpa using Finset.softmax_const (s := (Finset.univ : Finset T)) Finset.univ_nonempty (c / τ) t

/-- For positive temperature `0 < τ`, `tempSoftmax τ z` strictly preserves non-strict logit
order: `(tempSoftmax τ z).weights t₁ ≤ (tempSoftmax τ z).weights t₂ ↔ z t₁ ≤ z t₂`. -/
theorem tempSoftmax_le_iff {τ : ℝ} (hτ : 0 < τ) (z : T → ℝ) (t₁ t₂ : T) :
    (tempSoftmax τ z).weights t₁ ≤ (tempSoftmax τ z).weights t₂ ↔ z t₁ ≤ z t₂ := by
  have hden : 0 < ∑ s : T, Real.exp (z s / τ) :=
    Finset.sum_exp_pos Finset.univ_nonempty (fun s ↦ z s / τ)
  rw [tempSoftmax_apply, tempSoftmax_apply, div_le_div_iff_of_pos_right hden,
    Real.exp_le_exp, div_le_div_iff_of_pos_right hτ]

/-- For positive temperature `0 < τ`, `tempSoftmax τ z` strictly preserves strict logit order. -/
theorem tempSoftmax_lt_iff {τ : ℝ} (hτ : 0 < τ) (z : T → ℝ) (t₁ t₂ : T) :
    (tempSoftmax τ z).weights t₁ < (tempSoftmax τ z).weights t₂ ↔ z t₁ < z t₂ := by
  have hden : 0 < ∑ s : T, Real.exp (z s / τ) :=
    Finset.sum_exp_pos Finset.univ_nonempty (fun s ↦ z s / τ)
  rw [tempSoftmax_apply, tempSoftmax_apply, div_lt_div_iff_of_pos_right hden,
    Real.exp_lt_exp, div_lt_div_iff_of_pos_right hτ]

/-- For `0 < τ`, a treatment `tStar` maximizes the softmax probability vector `tempSoftmax τ (f x)`
if and only if it maximizes the pre-softmax score vector `f x`. -/
theorem isOptimalTreatment_tempSoftmax_iff {τ : ℝ} (hτ : 0 < τ) (f : X → T → ℝ) (x : X)
    (tStar : T) :
    IsOptimalTreatment (fun q t ↦ (tempSoftmax τ (f q)).weights t) x tStar ↔
      IsOptimalTreatment f x tStar := by
  simp_rw [isOptimalTreatment_iff, tempSoftmax_le_iff hτ]

/-- Softmax-weighted surrogate regret objective
$\frac{1}{n} \sum_{i=1}^n (\hat{Y}_{x_i}(t_i^*) - \sum_{t \in \mathcal{T}} \hat{Y}_{x_i}(t)
\mathrm{softmax}_\tau(f(x_i))_t)$ for a logit-scoring network `f : X → T → ℝ`. -/
@[nolint defsWithUnderscore]
noncomputable def softmaxSurrogateRegret (τ : ℝ) {n : ℕ} (x : Fin n → X) (Y : X → T → ℝ)
    (f : X → T → ℝ) : ℝ :=
  stochasticEmpiricalRegret x Y (fun q ↦ tempSoftmax τ (f q))

lemma softmaxSurrogateRegret_def (τ : ℝ) {n : ℕ} (x : Fin n → X) (Y : X → T → ℝ)
    (f : X → T → ℝ) :
    softmaxSurrogateRegret τ x Y f =
      (n : ℝ)⁻¹ * ∑ i : Fin n,
        (optimalUtility Y (x i) - ∑ t : T, (tempSoftmax τ (f (x i))).weights t * Y (x i) t) := by
  rfl

/-- Softmax-weighted surrogate regret is always nonnegative. -/
theorem softmaxSurrogateRegret_nonneg (τ : ℝ) {n : ℕ} (x : Fin n → X) (Y : X → T → ℝ)
    (f : X → T → ℝ) :
    0 ≤ softmaxSurrogateRegret τ x Y f :=
  stochasticEmpiricalRegret_nonneg x Y (fun q ↦ tempSoftmax τ (f q))

end TemperatureSoftmax

end Papers.arxiv_2505_16037
