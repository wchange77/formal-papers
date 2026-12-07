module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boyu Pang, Kostas Margellos, "Efficient
   Quantification of Time-Series Prediction Error: Optimal Selection Conformal Prediction",
   arXiv:2511.02103, https://arxiv.org/abs/2511.02103. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Module.Convex
public import TauCeti.Data.Fin.Tuple.OrderStatistic
public import PaperLib.Probability.Exchangeability.Randomization

/-!
# Problem Setting, Trajectory Regions, Order Statistics, and Predictor Interfaces

This module formalizes under standard Lean axioms the core problem setting, decoupled trajectory
abstraction regions, average radius functional, conformal quantile ranks, guarded $1$-indexed order
statistics, finite-sample exchangeability, marginal coverage validity, and predictor efficiency
comparison from Boyu Pang and Kostas Margellos, *"Efficient Quantification of Time-Series Prediction
Error: Optimal Selection Conformal Prediction"* (`arXiv:2511.02103`).

Over a discrete horizon $T \in \mathbb{N}$ in a state space $E$, nominal and true trajectories
$\hat{\mathbf{Y}}_{0:T-1}, \mathbf{Y}_{0:T-1} : \mathrm{Fin}\,T \to E$ induce the residual sequence
$\tilde{Y}_t = Y_t - \hat{Y}_t$ and decoupled product prediction sets
$\bigotimes_{t=0}^{T-1} \mathcal{C}_t$. For calibration sample size $n$ and error level
$\varepsilon \in (0, 1)$, the conformal quantile rank $p = \lceil (1 - \varepsilon)(n + 1) \rceil$
and guarded $1$-indexed $p$-th smallest order statistic built on `TauCeti.orderStatistic` underpin
inductive conformal prediction and Optimal Selection Conformal Prediction (OSCP).

## Main declarations

- `Papers.arxiv_2511_02103.residualSeq`, `Papers.arxiv_2511_02103.decoupledRegion`,
  `Papers.arxiv_2511_02103.normBallProduct`,
  `Papers.arxiv_2511_02103.eq_of_normBallProduct_eq`,
  `Papers.arxiv_2511_02103.averageRadius`: trajectory residuals, decoupled Cartesian product
  regions, closed norm-ball trajectory products, uniqueness of nonnegative step radii on nontrivial
  real normed spaces, and horizon average radius $\frac{1}{T} \sum_{t=0}^{T-1} r_t$.
- `Papers.arxiv_2511_02103.conformalRank`, `Papers.arxiv_2511_02103.kthSmallest`: conformal
  quantile rank $\lceil (1 - \varepsilon)(n + 1) \rceil$ and guarded $1$-indexed $p$-th smallest
  entry via `TauCeti.orderStatistic`, with counting, tie-free, monotonicity, permutation-invariance,
  translation-equivariance, and Borel measurability lemmas.
- `Papers.arxiv_2511_02103.IsExchangeableCollection`,
  `Papers.arxiv_2511_02103.IsValidPredictor`,
  `Papers.arxiv_2511_02103.IsMoreEfficient`: finite-sample exchangeability via
  `ProbabilityTheory.IsExchangeable`, $(1 - \varepsilon)$ marginal validity, and strict predictor
  efficiency comparison.

## Source correspondence

- `ArXiv_version.tex` (`arXiv:2511.02103`):
  - Section II-A, Definition 1,
    Definition 2, eq., and decoupled product
    equations: `residualSeq`, `decoupledRegion`, `normBallProduct`, `IsExchangeableCollection`,
    `IsValidPredictor`, `isValidPredictor_decoupled_iff`.
  - Section II-B and Definition 3:
    `conformalRank`, `kthSmallest`, `IsMoreEfficient`, `averageRadius`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_02103

open MeasureTheory

/-! ### Trajectories, Residuals, Decoupled Product Regions, and Average Radius -/

section TrajectoriesAndRegions

/-- Residual trajectory $\tilde{Y}_t = Y_t - \hat{Y}_t$ between a true trajectory `y` and a nominal
predicted trajectory `hatY` over horizon $T$. -/
def residualSeq {T : ℕ} {E : Type*} [Sub E] (y hatY : Fin T → E) : Fin T → E :=
  fun t ↦ y t - hatY t

/-- Definitional expansion of `residualSeq` as pointwise trajectory subtraction. -/
lemma residualSeq_def {T : ℕ} {E : Type*} [Sub E] (y hatY : Fin T → E) :
    residualSeq y hatY = fun t ↦ y t - hatY t := by
  rfl

/-- Pointwise evaluation of `residualSeq` at time step `t`. -/
@[simp, grind =]
lemma residualSeq_apply {T : ℕ} {E : Type*} [Sub E] (y hatY : Fin T → E) (t : Fin T) :
    residualSeq y hatY t = y t - hatY t := by
  rfl

/-- Agreement of `residualSeq` with subtraction in the Pi type `Fin T → E`. -/
lemma residualSeq_eq_sub {T : ℕ} {E : Type*} [Sub E] (y hatY : Fin T → E) :
    residualSeq y hatY = y - hatY := by
  rfl

/-- Joint measurability of `residualSeq` when subtraction on `E` is jointly measurable. -/
@[fun_prop]
lemma measurable_residualSeq {T : ℕ} {E : Type*} [MeasurableSpace E] [Sub E] [MeasurableSub₂ E] :
    Measurable fun p : (Fin T → E) × (Fin T → E) ↦ residualSeq p.1 p.2 :=
  Measurable.of_eval fun t ↦
    ((measurable_pi_apply t).comp measurable_fst).sub ((measurable_pi_apply t).comp measurable_snd)

/-- Decoupled Cartesian product region $\bigotimes_{t=0}^{T-1} \mathcal{C}_t$ in trajectory space
$\mathrm{Fin}\,T \to E$ associated with per-step abstraction sets `C t`. -/
def decoupledRegion {T : ℕ} {E : Type*} (C : Fin T → Set E) : Set (Fin T → E) :=
  Set.pi Set.univ C

/-- Definitional expansion of `decoupledRegion` as `Set.pi Set.univ C`. -/
lemma decoupledRegion_def {T : ℕ} {E : Type*} (C : Fin T → Set E) :
    decoupledRegion C = Set.pi Set.univ C := by
  rfl

/-- A trajectory `y` belongs to `decoupledRegion C` if and only if `y t ∈ C t` at every time step
`t`. -/
@[simp, grind =]
lemma mem_decoupledRegion_iff {T : ℕ} {E : Type*} {C : Fin T → Set E} {y : Fin T → E} :
    y ∈ decoupledRegion C ↔ ∀ t, y t ∈ C t := by
  simp [decoupledRegion]

/-- A decoupled product region of closed per-step sets is closed in the product topology. -/
lemma isClosed_decoupledRegion {T : ℕ} {E : Type*} [TopologicalSpace E]
    {C : Fin T → Set E} (hC : ∀ t, IsClosed (C t)) :
    IsClosed (decoupledRegion C) :=
  isClosed_set_pi fun t _ ↦ hC t

/-- A decoupled product region of bounded per-step sets is bounded in the product metric. -/
lemma isBounded_decoupledRegion {T : ℕ} {E : Type*} [PseudoMetricSpace E]
    {C : Fin T → Set E} (hC : ∀ t, Bornology.IsBounded (C t)) :
    Bornology.IsBounded (decoupledRegion C) :=
  Bornology.isBounded_pi.mpr (Or.inr hC)

/-- A decoupled product region of convex per-step sets is convex over $\mathbb{R}$. -/
lemma convex_decoupledRegion {T : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {C : Fin T → Set E} (hC : ∀ t, Convex ℝ (C t)) :
    Convex ℝ (decoupledRegion C) :=
  convex_pi fun t _ ↦ hC t

/-- A decoupled product region of measurable per-step sets is measurable in the product
$\sigma$-algebra. -/
lemma measurableSet_decoupledRegion {T : ℕ} {E : Type*} [MeasurableSpace E]
    {C : Fin T → Set E} (hC : ∀ t, MeasurableSet (C t)) :
    MeasurableSet (decoupledRegion C) :=
  MeasurableSet.univ_pi hC

/-- Product of closed metric balls $\bigotimes_{t=0}^{T-1} \overline{B}(\hat{Y}_t, r_t)$ centered
around nominal trajectory `hatY` with step radii `r`. -/
def normBallProduct {T : ℕ} {E : Type*} [PseudoMetricSpace E]
    (hatY : Fin T → E) (r : Fin T → ℝ) : Set (Fin T → E) :=
  decoupledRegion fun t ↦ Metric.closedBall (hatY t) (r t)

/-- Definitional expansion of `normBallProduct` via `decoupledRegion` and `Metric.closedBall`. -/
lemma normBallProduct_def {T : ℕ} {E : Type*} [PseudoMetricSpace E]
    (hatY : Fin T → E) (r : Fin T → ℝ) :
    normBallProduct hatY r = decoupledRegion fun t ↦ Metric.closedBall (hatY t) (r t) := by
  rfl

/-- Metric characterization of membership in `normBallProduct hatY r`. -/
@[simp, grind =]
lemma mem_normBallProduct_iff {T : ℕ} {E : Type*} [PseudoMetricSpace E]
    {hatY : Fin T → E} {r : Fin T → ℝ} {y : Fin T → E} :
    y ∈ normBallProduct hatY r ↔ ∀ t, dist (y t) (hatY t) ≤ r t := by
  simp [normBallProduct]

/-- Norm characterization of membership in `normBallProduct hatY r` in a seminormed additive
commutative group. -/
lemma mem_normBallProduct_iff_norm {T : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    {hatY : Fin T → E} {r : Fin T → ℝ} {y : Fin T → E} :
    y ∈ normBallProduct hatY r ↔ ∀ t, ‖y t - hatY t‖ ≤ r t := by
  simp [dist_eq_norm]

/-- Residual-norm characterization of membership in `normBallProduct hatY r`. -/
lemma mem_normBallProduct_iff_residualSeq {T : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    {hatY : Fin T → E} {r : Fin T → ℝ} {y : Fin T → E} :
    y ∈ normBallProduct hatY r ↔ ∀ t, ‖residualSeq y hatY t‖ ≤ r t := by
  simp [dist_eq_norm]

/-- Every `normBallProduct` is closed in the product topology. -/
lemma isClosed_normBallProduct {T : ℕ} {E : Type*} [PseudoMetricSpace E]
    (hatY : Fin T → E) (r : Fin T → ℝ) :
    IsClosed (normBallProduct hatY r) :=
  isClosed_decoupledRegion fun _ ↦ Metric.isClosed_closedBall

/-- Every `normBallProduct` is bounded in the product metric. -/
lemma isBounded_normBallProduct {T : ℕ} {E : Type*} [PseudoMetricSpace E]
    (hatY : Fin T → E) (r : Fin T → ℝ) :
    Bornology.IsBounded (normBallProduct hatY r) :=
  isBounded_decoupledRegion fun _ ↦ Metric.isBounded_closedBall

/-- Over a normed $\mathbb{R}$-vector space, every `normBallProduct` is convex. -/
lemma convex_normBallProduct {T : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hatY : Fin T → E) (r : Fin T → ℝ) :
    Convex ℝ (normBallProduct hatY r) :=
  convex_decoupledRegion fun t ↦ convex_closedBall (hatY t) (r t)

/-- Over a pseudo-metric space with measurable open sets, every `normBallProduct` is measurable. -/
lemma measurableSet_normBallProduct {T : ℕ} {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E]
    (hatY : Fin T → E) (r : Fin T → ℝ) :
    MeasurableSet (normBallProduct hatY r) :=
  measurableSet_decoupledRegion fun _ ↦ Metric.isClosed_closedBall.measurableSet

private lemma normBallProduct_radius_le_of_subset {T : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    {hatY : Fin T → E} {r₁ r₂ : Fin T → ℝ} (hr₁ : 0 ≤ r₁)
    (hsub : normBallProduct hatY r₁ ⊆ normBallProduct hatY r₂) :
    r₁ ≤ r₂ := by
  classical
  intro t
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let u : E := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv_pos), inv_mul_cancel₀ hv_pos.ne']
  let y : Fin T → E := Function.update hatY t (hatY t + r₁ t • u)
  have hy_mem₁ : y ∈ normBallProduct hatY r₁ := by
    rw [mem_normBallProduct_iff_norm]
    intro s
    by_cases hst : s = t
    · subst hst
      simp only [y, Function.update_self, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hu,
        mul_one, abs_of_nonneg (hr₁ s)]
      exact le_rfl
    · simp only [y, Function.update_of_ne hst, sub_self, norm_zero]
      exact hr₁ s
  have hy_mem₂ := (mem_normBallProduct_iff_norm.mp (hsub hy_mem₁)) t
  simpa only [y, Function.update_self, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hu,
    mul_one, abs_of_nonneg (hr₁ t)] using hy_mem₂

/-- In a nontrivial real normed space, a product of closed balls around `hatY` uniquely determines
its nonnegative radius vector `r`. -/
theorem eq_of_normBallProduct_eq {T : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    {hatY : Fin T → E} {r₁ r₂ : Fin T → ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (h_eq : normBallProduct hatY r₁ = normBallProduct hatY r₂) :
    r₁ = r₂ :=
  le_antisymm
    (normBallProduct_radius_le_of_subset hr₁ h_eq.subset)
    (normBallProduct_radius_le_of_subset hr₂ h_eq.symm.subset)

/-- Horizon average radius $\frac{1}{T} \sum_{t=0}^{T-1} r_t$ across time horizon $T$ (meaningful
for positive horizons `[NeZero T]`). -/
noncomputable def averageRadius {T : ℕ} (r : Fin T → ℝ) : ℝ :=
  (∑ t : Fin T, r t) / (T : ℝ)

/-- Definitional expansion of `averageRadius`. -/
lemma averageRadius_def {T : ℕ} (r : Fin T → ℝ) :
    averageRadius r = (∑ t : Fin T, r t) / (T : ℝ) := by
  rfl

/-- `averageRadius` is nonnegative whenever all step radii are nonnegative. -/
lemma averageRadius_nonneg {T : ℕ} {r : Fin T → ℝ} (hr : ∀ t, 0 ≤ r t) :
    0 ≤ averageRadius r :=
  div_nonneg (Finset.sum_nonneg fun t _ ↦ hr t) (Nat.cast_nonneg T)

/-- Over a positive horizon $T \ge 1$, `averageRadius r₁ ≤ averageRadius r₂` is equivalent to
comparing the unnormalized radius sums $\sum_t r_{1, t} \le \sum_t r_{2, t}$. -/
@[simp, grind =]
lemma averageRadius_le_iff {T : ℕ} [NeZero T] {r₁ r₂ : Fin T → ℝ} :
    averageRadius r₁ ≤ averageRadius r₂ ↔ ∑ t : Fin T, r₁ t ≤ ∑ t : Fin T, r₂ t := by
  have hT : (0 : ℝ) < T := Nat.cast_pos.mpr (NeZero.pos T)
  exact div_le_div_iff_of_pos_right hT

/-- Over a positive horizon $T \ge 1$, strict comparison of `averageRadius` is equivalent to strict
comparison of the radius sums. -/
@[simp, grind =]
lemma averageRadius_lt_iff {T : ℕ} [NeZero T] {r₁ r₂ : Fin T → ℝ} :
    averageRadius r₁ < averageRadius r₂ ↔ ∑ t : Fin T, r₁ t < ∑ t : Fin T, r₂ t := by
  have hT : (0 : ℝ) < T := Nat.cast_pos.mpr (NeZero.pos T)
  exact div_lt_div_iff_of_pos_right hT

/-- Adding a uniform shift `q` to every step radius shifts `averageRadius` by `q`. -/
@[simp]
lemma averageRadius_add_const {T : ℕ} [NeZero T] (r : Fin T → ℝ) (q : ℝ) :
    averageRadius (fun t ↦ q + r t) = q + averageRadius r := by
  have hT : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne T)
  rw [averageRadius, averageRadius, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, add_div, mul_div_cancel_left₀ q hT]

end TrajectoriesAndRegions

/-! ### Conformal Quantile Rank and Guarded 1-Indexed Order Statistics -/

section OrderStatistics

/-- Conformal quantile rank $\lceil (1 - \varepsilon)(n + 1) \rceil$ in $\mathbb{N}$ for error level
`ε` and calibration sample size `n`. -/
noncomputable def conformalRank (ε : ℝ) (n : ℕ) : ℕ :=
  ⌈(1 - ε) * ((n : ℝ) + 1)⌉₊

/-- Definitional expansion of `conformalRank`. -/
lemma conformalRank_def (ε : ℝ) (n : ℕ) :
    conformalRank ε n = ⌈(1 - ε) * ((n : ℝ) + 1)⌉₊ := by
  rfl

/-- For $\varepsilon \le 1$, casting `conformalRank ε n` to $\mathbb{Z}$ agrees with the integer
ceiling $\lceil (1 - \varepsilon)(n + 1) \rceil$. -/
lemma natCast_conformalRank {ε : ℝ} (hε : ε ≤ 1) (n : ℕ) :
    (conformalRank ε n : ℤ) = ⌈(1 - ε) * ((n : ℝ) + 1)⌉ := by
  have hnonneg : 0 ≤ (1 - ε) * ((n : ℝ) + 1) :=
    mul_nonneg (sub_nonneg.mpr hε) (by positivity)
  rw [conformalRank_def]
  exact (Int.ceil_eq_iff.mpr ⟨by
    rcases eq_or_lt_of_le hnonneg with h0 | hpos
    · simp [← h0]
    · have hlt := Nat.ceil_lt_add_one hnonneg
      have hcpos : 1 ≤ ⌈(1 - ε) * ((n : ℝ) + 1)⌉₊ := Nat.ceil_pos.mpr hpos
      push_cast
      linarith,
    by exact_mod_cast Nat.le_ceil _⟩).symm

/-- Whenever $\varepsilon < 1$, the conformal quantile rank satisfies
$1 \le \mathrm{conformalRank}(\varepsilon, n)$. -/
lemma one_le_conformalRank {ε : ℝ} {n : ℕ} (hε : ε < 1) :
    1 ≤ conformalRank ε n := by
  rw [conformalRank_def]
  exact Nat.ceil_pos.mpr (mul_pos (sub_pos.mpr hε) (by positivity))

/-- Fundamental lower bound
$(1 - \varepsilon)(n + 1) \le \mathrm{conformalRank}(\varepsilon, n)$. -/
lemma le_cast_conformalRank (ε : ℝ) (n : ℕ) :
    (1 - ε) * ((n : ℝ) + 1) ≤ (conformalRank ε n : ℝ) := by
  exact Nat.le_ceil _

/-- `conformalRank ε n ≤ n` holds if and only if $(1 - \varepsilon)(n + 1) \le n$. -/
lemma conformalRank_le_self_iff {ε : ℝ} {n : ℕ} :
    conformalRank ε n ≤ n ↔ (1 - ε) * ((n : ℝ) + 1) ≤ n := by
  exact Nat.ceil_le

/-- Whenever $0 < \varepsilon$, the conformal quantile rank is at most $n + 1$. -/
lemma conformalRank_le_succ {ε : ℝ} {n : ℕ} (hε : 0 < ε) :
    conformalRank ε n ≤ n + 1 := by
  rw [conformalRank_def, Nat.ceil_le]
  push_cast
  nlinarith

/-- Guarded $1$-indexed $p$-th smallest entry of a real tuple `x : Fin n → ℝ` for $1 \le p \le n$,
defined as the $0$-indexed $(p - 1)$-st order statistic `TauCeti.orderStatistic`. -/
noncomputable def kthSmallest {n : ℕ} (p : ℕ) (hp₁ : 1 ≤ p) (hpn : p ≤ n)
    (x : Fin n → ℝ) : ℝ :=
  TauCeti.orderStatistic ⟨p - 1, by omega⟩ x

/-- Definitional expansion of `kthSmallest` via `TauCeti.orderStatistic`. -/
lemma kthSmallest_def {n : ℕ} (p : ℕ) (hp₁ : 1 ≤ p) (hpn : p ≤ n) (x : Fin n → ℝ) :
    kthSmallest p hp₁ hpn x = TauCeti.orderStatistic ⟨p - 1, by omega⟩ x := by
  rfl

/-- Counting characterization of non-strict upper bounds on `kthSmallest`: the $p$-th smallest
entry of `x` is at most `t` if and only if at least `p` coordinates of `x` are at most `t`. -/
@[simp, grind =]
lemma kthSmallest_le_iff {n : ℕ} (p : ℕ) (hp₁ : 1 ≤ p) (hpn : p ≤ n)
    (x : Fin n → ℝ) (t : ℝ) :
    kthSmallest p hp₁ hpn x ≤ t ↔
      p ≤ (Finset.univ.filter fun i : Fin n ↦ x i ≤ t).card := by
  rw [kthSmallest_def, TauCeti.orderStatistic_le_iff]
  dsimp only
  omega

/-- Counting characterization of strict upper bounds on `kthSmallest`: the $p$-th smallest entry of
`x` is strictly below `t` if and only if at least `p` coordinates of `x` are strictly below `t`. -/
@[simp, grind =]
lemma kthSmallest_lt_iff {n : ℕ} (p : ℕ) (hp₁ : 1 ≤ p) (hpn : p ≤ n)
    (x : Fin n → ℝ) (t : ℝ) :
    kthSmallest p hp₁ hpn x < t ↔
      p ≤ (Finset.univ.filter fun i : Fin n ↦ x i < t).card := by
  rw [kthSmallest_def, TauCeti.orderStatistic_lt_iff]
  dsimp only
  omega

/-- At least `p` entries of `x` are less than or equal to its $p$-th smallest entry. -/
lemma card_le_kthSmallest_ge {n : ℕ} (p : ℕ) (hp₁ : 1 ≤ p) (hpn : p ≤ n)
    (x : Fin n → ℝ) :
    p ≤ (Finset.univ.filter fun i : Fin n ↦ x i ≤ kthSmallest p hp₁ hpn x).card :=
  (kthSmallest_le_iff p hp₁ hpn x _).mp le_rfl

/-- When `x` has pairwise distinct entries (`Function.Injective x`), the number of coordinates at
most the $p$-th smallest entry equals `p` exactly. -/
lemma card_le_kthSmallest_eq_of_injective {n : ℕ} (p : ℕ) (hp₁ : 1 ≤ p) (hpn : p ≤ n)
    {x : Fin n → ℝ} (hx : Function.Injective x) :
    (Finset.univ.filter fun i : Fin n ↦ x i ≤ kthSmallest p hp₁ hpn x).card = p := by
  let k : Fin n := ⟨p - 1, by omega⟩
  let σ : Equiv.Perm (Fin n) := Tuple.sort x
  have hstrict : StrictMono (x ∘ σ) :=
    (Tuple.monotone_sort x).strictMono_of_injective (hx.comp σ.injective)
  have hcard :
      (Finset.univ.filter fun j : Fin n ↦ x (σ j) ≤ x (σ k)).card =
        (Finset.univ.filter fun i : Fin n ↦ x i ≤ x (σ k)).card :=
    Finset.card_equiv σ (by simp)
  rw [kthSmallest_def, TauCeti.orderStatistic_def, ← hcard]
  have hfilter :
      (Finset.univ.filter fun j : Fin n ↦ x (σ j) ≤ x (σ k)) = Finset.Iic k := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic]
    exact hstrict.le_iff_le
  rw [hfilter, Fin.card_Iic]
  dsimp only [k]
  omega

/-- Pointwise monotonicity of the $p$-th smallest order statistic in the tuple `x`. -/
lemma kthSmallest_mono {n : ℕ} (p : ℕ) (hp₁ : 1 ≤ p) (hpn : p ≤ n) :
    Monotone (kthSmallest p hp₁ hpn) := by
  intro x y hxy
  rw [kthSmallest_le_iff]
  refine (card_le_kthSmallest_ge p hp₁ hpn y).trans (Finset.card_le_card fun i hi ↦ ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact (hxy i).trans hi

/-- Monotonicity of `kthSmallest` in the rank argument $p \le q$. -/
lemma kthSmallest_le_of_le_rank {n : ℕ} {p q : ℕ} (hp₁ : 1 ≤ p) (hpn : p ≤ n)
    (hq₁ : 1 ≤ q) (hqn : q ≤ n) (hpq : p ≤ q) (x : Fin n → ℝ) :
    kthSmallest p hp₁ hpn x ≤ kthSmallest q hq₁ hqn x := by
  rw [kthSmallest_le_iff]
  exact hpq.trans (card_le_kthSmallest_ge q hq₁ hqn x)

/-- Nonnegativity of `kthSmallest` for tuples with nonnegative entries. -/
lemma kthSmallest_nonneg {n : ℕ} (p : ℕ) (hp₁ : 1 ≤ p) (hpn : p ≤ n)
    {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    0 ≤ kthSmallest p hp₁ hpn x := by
  rw [kthSmallest_def, TauCeti.orderStatistic_def]
  exact hx _

/-- Every entry `kthSmallest p hp₁ hpn x` is achieved at some coordinate `i : Fin n`. -/
lemma exists_eq_kthSmallest {n : ℕ} (p : ℕ) (hp₁ : 1 ≤ p) (hpn : p ≤ n) (x : Fin n → ℝ) :
    ∃ i : Fin n, x i = kthSmallest p hp₁ hpn x := by
  refine ⟨Tuple.sort x ⟨p - 1, by omega⟩, ?_⟩
  rw [kthSmallest_def, TauCeti.orderStatistic_def]

/-- If `c ≤ x i` for all coordinates `i`, then `c` is at most the $p$-th smallest entry. -/
lemma le_kthSmallest_of_forall_le {n : ℕ} (p : ℕ) (hp₁ : 1 ≤ p) (hpn : p ≤ n)
    {x : Fin n → ℝ} {c : ℝ} (hc : ∀ i, c ≤ x i) :
    c ≤ kthSmallest p hp₁ hpn x := by
  obtain ⟨i, hi⟩ := exists_eq_kthSmallest p hp₁ hpn x
  exact hi ▸ hc i

/-- If a subset `s : Finset (Fin n)` of size at least `p` satisfies `x i ≤ c` for all `i ∈ s`,
then `kthSmallest p hp₁ hpn x ≤ c`. -/
lemma kthSmallest_le_of_card_le {n : ℕ} (p : ℕ) (hp₁ : 1 ≤ p) (hpn : p ≤ n)
    {x : Fin n → ℝ} {c : ℝ} {s : Finset (Fin n)} (hs : p ≤ s.card)
    (hxc : ∀ i ∈ s, x i ≤ c) :
    kthSmallest p hp₁ hpn x ≤ c := by
  rw [kthSmallest_le_iff]
  refine hs.trans (Finset.card_le_card fun i hi ↦ ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact hxc i hi

/-- Invariance of `kthSmallest` under coordinate permutations. -/
@[simp]
lemma kthSmallest_comp_perm {n : ℕ} (p : ℕ) (hp₁ : 1 ≤ p) (hpn : p ≤ n)
    (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    kthSmallest p hp₁ hpn (x ∘ σ) = kthSmallest p hp₁ hpn x := by
  exact TauCeti.orderStatistic_comp_perm ⟨p - 1, by omega⟩ x σ

/-- Translation equivariance of `kthSmallest` under adding a constant `c` to every coordinate. -/
lemma kthSmallest_add_const {n : ℕ} (p : ℕ) (hp₁ : 1 ≤ p) (hpn : p ≤ n)
    (x : Fin n → ℝ) (c : ℝ) :
    kthSmallest p hp₁ hpn (fun i ↦ x i + c) = kthSmallest p hp₁ hpn x + c := by
  simpa only [kthSmallest_def, Function.comp_def] using
    TauCeti.orderStatistic_comp_of_monotone (fun r : ℝ ↦ r + c)
      (fun _ _ h ↦ add_le_add_left h c) ⟨p - 1, by omega⟩ x

/-- Borel measurability of `kthSmallest` on `Fin n → ℝ`. -/
@[fun_prop]
lemma measurable_kthSmallest {n : ℕ} (p : ℕ) (hp₁ : 1 ≤ p) (hpn : p ≤ n) :
    Measurable (kthSmallest p hp₁ hpn) := by
  exact TauCeti.measurable_orderStatistic ⟨p - 1, by omega⟩

end OrderStatistics

/-! ### Exchangeability, Marginal Validity, and Predictor Efficiency Interfaces -/

section ExchangeabilityValidityEfficiency

/-- Finite-sample exchangeability of an $N$-element random collection `X : Ω → Fin N → α` under a
measure `P`, defined via `ProbabilityTheory.IsExchangeable`. -/
def IsExchangeableCollection {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {N : ℕ} (X : Ω → Fin N → α) (P : Measure Ω) : Prop :=
  ProbabilityTheory.IsExchangeable X P

/-- Definitional expansion of `IsExchangeableCollection` via `ProbabilityTheory.IsExchangeable`. -/
lemma isExchangeableCollection_def {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {N : ℕ} (X : Ω → Fin N → α) (P : Measure Ω) :
    IsExchangeableCollection X P = ProbabilityTheory.IsExchangeable X P := by
  rfl

/-- Explicit permutation-invariance characterization of `IsExchangeableCollection`. -/
@[simp, grind =]
lemma isExchangeableCollection_iff {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {N : ℕ} {X : Ω → Fin N → α} {P : Measure Ω} :
    IsExchangeableCollection X P ↔
      ∀ σ : Equiv.Perm (Fin N),
        Measure.map (fun ω j ↦ X ω (σ j)) P = Measure.map X P := by
  exact Iff.rfl

/-- Mutually independent and identically distributed random collections on a probability space are
exchangeable. -/
theorem IsExchangeableCollection.of_iIndepFun_of_identDistrib
    {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] {N : ℕ}
    {X : Ω → Fin N → α} {P : Measure Ω} [IsProbabilityMeasure P]
    (h_indep : ProbabilityTheory.iIndepFun (fun i ω ↦ X ω i) P)
    (h_ident : ∀ i j : Fin N,
      ProbabilityTheory.IdentDistrib (fun ω ↦ X ω i) (fun ω ↦ X ω j) P P) :
    IsExchangeableCollection X P := by
  exact ProbabilityTheory.IsExchangeable.of_iIndepFun_of_identDistrib h_indep h_ident

/-- Applying a measurable map coordinatewise to a $P$-almost everywhere measurable exchangeable
collection preserves exchangeability. -/
theorem IsExchangeableCollection.map {Ω α β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β] {N : ℕ}
    {X : Ω → Fin N → α} {P : Measure Ω}
    (hX_exch : IsExchangeableCollection X P) (hX_meas : AEMeasurable X P)
    {f : α → β} (hf : Measurable f) :
    IsExchangeableCollection (fun ω j ↦ f (X ω j)) P := by
  rw [isExchangeableCollection_iff]
  intro σ
  let F : (Fin N → α) → (Fin N → β) := fun u j ↦ f (u j)
  have hF : Measurable F := Measurable.of_eval fun j ↦ hf.comp (measurable_pi_apply j)
  have h_lhs : (fun ω j ↦ f (X ω (σ j))) = F ∘ fun ω j ↦ X ω (σ j) := rfl
  have h_rhs : (fun ω j ↦ f (X ω j)) = F ∘ X := rfl
  rw [h_lhs, h_rhs,
    ← AEMeasurable.map_map_of_aemeasurable hF.aemeasurable
      (ProbabilityTheory.aemeasurable_comp_perm hX_meas σ),
    hX_exch σ, AEMeasurable.map_map_of_aemeasurable hF.aemeasurable hX_meas]

/-- Marginal validity of a set-valued conformal predictor `Γ` at error level `ε` under joint
measure `P`: the coverage probability that `Ynew ω` lies in `Γ ω (hatYnew ω)` is at least
$1 - \varepsilon$. -/
def IsValidPredictor {Ω γ Y : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (ε : ℝ) (Γ : Ω → γ → Set Y)
    (Ynew : Ω → Y) (hatYnew : Ω → γ) : Prop :=
  1 - ε ≤ P.real {ω | Ynew ω ∈ Γ ω (hatYnew ω)}

/-- Definitional expansion of `IsValidPredictor`. -/
lemma isValidPredictor_def {Ω γ Y : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (ε : ℝ) (Γ : Ω → γ → Set Y)
    (Ynew : Ω → Y) (hatYnew : Ω → γ) :
    IsValidPredictor P ε Γ Ynew hatYnew =
      (1 - ε ≤ P.real {ω | Ynew ω ∈ Γ ω (hatYnew ω)}) := by
  rfl

/-- Coverage-probability characterization of `IsValidPredictor`. -/
@[simp, grind =]
lemma isValidPredictor_iff {Ω γ Y : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ε : ℝ} {Γ : Ω → γ → Set Y}
    {Ynew : Ω → Y} {hatYnew : Ω → γ} :
    IsValidPredictor P ε Γ Ynew hatYnew ↔
      1 - ε ≤ P.real {ω | Ynew ω ∈ Γ ω (hatYnew ω)} := by
  exact Iff.rfl

/-- Equivalence between validity of a decoupled trajectory predictor and simultaneous step-wise
containment across all horizon steps $t \in \mathrm{Fin}\,T$. -/
lemma isValidPredictor_decoupled_iff {Ω γ E : Type*} [MeasurableSpace Ω] {T : ℕ}
    {P : Measure Ω} {ε : ℝ}
    {C : Ω → γ → Fin T → Set E} {Ynew : Ω → Fin T → E} {hatYnew : Ω → γ} :
    IsValidPredictor P ε (fun ω g ↦ decoupledRegion (C ω g)) Ynew hatYnew ↔
      1 - ε ≤ P.real {ω | ∀ t : Fin T, Ynew ω t ∈ C ω (hatYnew ω) t} := by
  simp

/-- Relative efficiency comparison between two conformal prediction methods `Γ₁` and `Γ₂` at a
fixed nominal input `hatY` with respect to an efficiency loss functional `Leff` (smaller loss is
more efficient). -/
def IsMoreEfficient {γ R : Type*} (Leff : R → ℝ) (hatY : γ)
    (Γ₁ Γ₂ : γ → R) : Prop :=
  Leff (Γ₁ hatY) < Leff (Γ₂ hatY)

/-- Definitional expansion of `IsMoreEfficient`. -/
lemma isMoreEfficient_def {γ R : Type*} (Leff : R → ℝ) (hatY : γ)
    (Γ₁ Γ₂ : γ → R) :
    IsMoreEfficient Leff hatY Γ₁ Γ₂ = (Leff (Γ₁ hatY) < Leff (Γ₂ hatY)) := by
  rfl

/-- Strict inequality characterization of `IsMoreEfficient`. -/
@[simp, grind =]
lemma isMoreEfficient_iff {γ R : Type*} {Leff : R → ℝ} {hatY : γ}
    {Γ₁ Γ₂ : γ → R} :
    IsMoreEfficient Leff hatY Γ₁ Γ₂ ↔ Leff (Γ₁ hatY) < Leff (Γ₂ hatY) := by
  exact Iff.rfl

/-- Irreflexivity of `IsMoreEfficient`. -/
lemma IsMoreEfficient.irrefl {γ R : Type*} (Leff : R → ℝ) (hatY : γ)
    (Γ : γ → R) :
    ¬ IsMoreEfficient Leff hatY Γ Γ := by
  exact lt_irrefl (Leff (Γ hatY))

/-- Transitivity of `IsMoreEfficient`. -/
lemma IsMoreEfficient.trans {γ R : Type*} {Leff : R → ℝ} {hatY : γ}
    {Γ₁ Γ₂ Γ₃ : γ → R}
    (h₁₂ : IsMoreEfficient Leff hatY Γ₁ Γ₂)
    (h₂₃ : IsMoreEfficient Leff hatY Γ₂ Γ₃) :
    IsMoreEfficient Leff hatY Γ₁ Γ₃ := by
  exact lt_trans h₁₂ h₂₃

/-- Asymmetry of `IsMoreEfficient`. -/
lemma IsMoreEfficient.asymm {γ R : Type*} {Leff : R → ℝ} {hatY : γ}
    {Γ₁ Γ₂ : γ → R} (h : IsMoreEfficient Leff hatY Γ₁ Γ₂) :
    ¬ IsMoreEfficient Leff hatY Γ₂ Γ₁ := by
  exact lt_asymm h

end ExchangeabilityValidityEfficiency

end Papers.arxiv_2511_02103
