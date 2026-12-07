module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marwa El Halabi, Suraj Srinivas, Simon
   Lacoste-Julien, "Data-Efficient Structured Pruning via Submodular Optimization",
   arXiv:2203.04940 (v1), https://arxiv.org/abs/2203.04940. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProbabilityMassFunction.Monad
public import Papers.arxiv_2203_04940.PruningObjectives

/-!
# Stochastic-Greedy Weakly Submodular Optimization and Source Discrepancy Counterexample

Probability-mass-function model of the `Stochastic-Greedy` subset-selection algorithm, uniform
without-replacement subset-sampling hit probabilities and single-step expected marginal gain
bounds, weakly submodular expected approximation guarantees, pruning objective instantiations, and
a concrete counterexample to the unadjusted `(1 - e^{-\gamma})` display for `arXiv:2203.04940v1`
under standard Lean axioms:

* **Finite-support PMF expectation and `Stochastic-Greedy` transitions**: finite expectation
  `pmfExpect`, uniform finite-set distribution `uniformFinsetPMF`, single-step transition
  `stochasticGreedyStep` sampling an `r`-element candidate subset (`r = min s |V \ S|`) uniformly
  without replacement from `V \ S` and inserting a marginal-gain maximizer, and `k`-step iterate
  `stochasticGreedyPMF` with support cardinality `|S| ≤ k`.
* **Uniform subset-sampling hit probability and single-step expected gain**: falling-factorial
  binomial ratio inequality `choose_sub_div_choose_le_pow`, uniform `powersetCard` hit-probability
  lower bound `powersetCard_hit_prob_ge`, and single-step expected gain bounds
  `stochasticGreedyStep_gain_ge_exp` and `stochasticGreedyStep_gain_ge` proved via symmetric
  subset-intersection double counting and exponential convexity.
* **Weakly submodular `Stochastic-Greedy` guarantees and pruning instantiations**: polynomial,
  multiplicative-exponential, and additive-`ε` expected approximation bounds
  (`stochasticGreedy_approx_pow`, `stochasticGreedy_approx_exp_mul`, `stochasticGreedy_approx`,
  and `stochasticGreedy_approx_of_support`), together with direct instantiations on
  `asymPruningObj` and `pruningObj` with ratio lower bound
  `sparseMinEigSq B (2 * k) / sparseMaxEigSq B (k + 1)`.
* **Source discrepancy counterexample**: `counterexample_stochasticGreedy_missing_eps` on
  `V = Fin 2`, `N = Fin 2`, `M = Fin 1` refuting the unadjusted `(1 - e^{-\gamma})` display.

## Main declarations

* `Papers.arxiv_2203_04940.pmfExpect`, `Papers.arxiv_2203_04940.uniformFinsetPMF`,
  `Papers.arxiv_2203_04940.stochasticGreedyStep`,
  `Papers.arxiv_2203_04940.stochasticGreedyPMF`
* `Papers.arxiv_2203_04940.choose_sub_div_choose_le_pow`,
  `Papers.arxiv_2203_04940.powersetCard_hit_prob_ge`,
  `Papers.arxiv_2203_04940.stochasticGreedyStep_gain_ge_exp`,
  `Papers.arxiv_2203_04940.stochasticGreedyStep_gain_ge`
* `Papers.arxiv_2203_04940.stochasticGreedy_approx_pow`,
  `Papers.arxiv_2203_04940.stochasticGreedy_approx_exp_mul`,
  `Papers.arxiv_2203_04940.stochasticGreedy_approx`,
  `Papers.arxiv_2203_04940.stochasticGreedy_approx_of_support`,
  `Papers.arxiv_2203_04940.stochasticGreedy_asymPruningObj_approx`,
  `Papers.arxiv_2203_04940.stochasticGreedy_pruningObj_approx`
* `Papers.arxiv_2203_04940.counterexample_stochasticGreedy_missing_eps`

## Source correspondence

* `onelayer-neurons.tex` (L109): expected `(1 - e^{-\gamma_{\hat{S}, k}} - \epsilon)` guarantee
  for `Stochastic-Greedy` (`stochasticGreedy_approx`, `stochasticGreedy_approx_of_support`,
  `stochasticGreedy_pruningObj_approx`, `stochasticGreedy_asymPruningObj_approx`).
* `appendix-proofs.tex` (, ,
  L204-239): Algorithm 2 (`stochasticGreedyStep`, `stochasticGreedyPMF`), Mirzasoleiman et al.
  (2015) Lemma 2 single-step expected gain (`stochasticGreedyStep_gain_ge_exp`,
  `stochasticGreedyStep_gain_ge`), and Proposition B.8 derivation lines L233-235
  (`stochasticGreedy_approx_pow`, `stochasticGreedy_approx_exp_mul`, `stochasticGreedy_approx`).

## Formalization Notes

* **Proposition B.8 statement display (`arXiv:2203.04940v1`, `appendix-proofs.tex` L221)**: The
  displayed inequality in Proposition B.8 writes
  `\mathbb{E}[F(\hat{S})] \ge (1 - e^{-\gamma_{\hat{S}, k}}) \max_{|S| \le k} F(S)`, omitting the
  additive `- \epsilon` term (or multiplicative `(1 - \epsilon)` exponent factor) derived at the
  end of its own proof (`appendix-proofs.tex` L233-235) and stated in the main text
  (`onelayer-neurons.tex` L109). `counterexample_stochasticGreedy_missing_eps` exhibits a
  full-rank instance on `V = Fin 2`, `N = Fin 2`, `M = Fin 1` (`A = 1`, `k = 1`, `s = 1`,
  `\epsilon = e^{-1/2}`) satisfying `s = (n / k) \log(1 / \epsilon)` and `\gamma_{U, 1} = 1` for
  all `U`, where `\mathbb{E}[F(\hat{S})] = 1/2 < (1 - e^{-1}) F(\{0\})`. All three sharp bounds
  from L233-235 are formalized in `stochasticGreedy_approx_pow`,
  `stochasticGreedy_approx_exp_mul`, and `stochasticGreedy_approx`.
-/

public section

namespace Papers.arxiv_2203_04940

open scoped BigOperators ENNReal InnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### 1. Finite-Support PMF Expectation, Uniform Sampling, and Stochastic-Greedy -/

/-- Real-valued expectation $\mathbb{E}_{a \sim p}[g(a)] = \sum_a p(a)\, g(a)$ of a function `g`
with respect to a probability mass function `p` on a finite type `α`. -/
noncomputable def pmfExpect {α : Type*} [Fintype α] (p : PMF α) (g : α → ℝ) : ℝ :=
  ∑ a : α, (p a).toReal * g a

/-- Definitional unfolding of `pmfExpect`. -/
theorem pmfExpect_def {α : Type*} [Fintype α] (p : PMF α) (g : α → ℝ) :
    pmfExpect p g = ∑ a : α, (p a).toReal * g a := by rfl

private theorem sum_pmf_toReal {α : Type*} [Fintype α] (p : PMF α) :
    ∑ a : α, (p a).toReal = 1 := by
  have htsum : ∑ a : α, p a = 1 := by
    simpa [tsum_fintype] using p.tsum_coe
  have htop : ∀ a ∈ (Finset.univ : Finset α), p a ≠ ⊤ := fun a _ ↦ p.apply_ne_top a
  calc ∑ a : α, (p a).toReal
      = (∑ a : α, p a).toReal := (ENNReal.toReal_sum htop).symm
    _ = 1 := by simp [htsum]

/-- Expectation of a constant function under any finite-support PMF equals the constant. -/
@[simp]
theorem pmfExpect_const {α : Type*} [Fintype α] (p : PMF α) (c : ℝ) :
    pmfExpect p (fun _ ↦ c) = c := by
  rw [pmfExpect_def, ← Finset.sum_mul, sum_pmf_toReal, one_mul]

/-- Additivity of `pmfExpect`. -/
theorem pmfExpect_add {α : Type*} [Fintype α] (p : PMF α) (g₁ g₂ : α → ℝ) :
    pmfExpect p (fun a ↦ g₁ a + g₂ a) = pmfExpect p g₁ + pmfExpect p g₂ := by
  simp only [pmfExpect_def, mul_add, Finset.sum_add_distrib]

/-- Linearity of `pmfExpect` with respect to subtraction. -/
theorem pmfExpect_sub {α : Type*} [Fintype α] (p : PMF α) (g₁ g₂ : α → ℝ) :
    pmfExpect p (fun a ↦ g₁ a - g₂ a) = pmfExpect p g₁ - pmfExpect p g₂ := by
  simp only [pmfExpect_def, mul_sub, Finset.sum_sub_distrib]

/-- Scalar homogeneity of `pmfExpect`. -/
theorem pmfExpect_const_mul {α : Type*} [Fintype α] (p : PMF α) (c : ℝ) (g : α → ℝ) :
    pmfExpect p (fun a ↦ c * g a) = c * pmfExpect p g := by
  rw [pmfExpect_def, pmfExpect_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  ring

/-- Support-aware monotonicity of `pmfExpect`: if `g₁ ≤ g₂` on `p.support`, then
`pmfExpect p g₁ ≤ pmfExpect p g₂`. -/
theorem pmfExpect_mono {α : Type*} [Fintype α] {p : PMF α} {g₁ g₂ : α → ℝ}
    (h : ∀ a ∈ p.support, g₁ a ≤ g₂ a) :
    pmfExpect p g₁ ≤ pmfExpect p g₂ := by
  rw [pmfExpect_def, pmfExpect_def]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  by_cases ha : a ∈ p.support
  · exact mul_le_mul_of_nonneg_left (h a ha) ENNReal.toReal_nonneg
  · have hp0 : p a = 0 := (p.apply_eq_zero_iff a).mpr ha
    simp [hp0]

/-- Nonnegativity of `pmfExpect` for functions nonnegative on `p.support`. -/
theorem pmfExpect_nonneg {α : Type*} [Fintype α] {p : PMF α} {g : α → ℝ}
    (h : ∀ a ∈ p.support, 0 ≤ g a) :
    0 ≤ pmfExpect p g := by
  have h0 : pmfExpect p (fun _ ↦ 0) ≤ pmfExpect p g := pmfExpect_mono h
  simpa using h0

/-- Expectation under a point-mass distribution `PMF.pure a` evaluates `g a`. -/
@[simp]
theorem pmfExpect_pure {α : Type*} [Fintype α] (a : α) (g : α → ℝ) :
    pmfExpect (PMF.pure a) g = g a := by
  classical
  rw [pmfExpect_def]
  have hsub : ∀ x : α, ((PMF.pure a) x).toReal * g x = if x = a then g a else 0 := fun x ↦ by
    rw [PMF.pure_apply]
    by_cases hx : x = a <;> simp [hx]
  simp_rw [hsub]
  simp

/-- Law of total expectation for `PMF.bind`. -/
@[simp]
theorem pmfExpect_bind {α β : Type*} [Fintype α] [Fintype β] (p : PMF α) (f : α → PMF β)
    (g : β → ℝ) :
    pmfExpect (p.bind f) g = pmfExpect p (fun a ↦ pmfExpect (f a) g) := by
  simp only [pmfExpect_def]
  have hbind : ∀ b : β, ((p.bind f) b).toReal = ∑ a : α, (p a).toReal * ((f a) b).toReal := by
    intro b
    have hsum : (p.bind f) b = ∑ a : α, p a * (f a) b := by
      rw [PMF.bind_apply, tsum_fintype]
    rw [hsum, ENNReal.toReal_sum]
    · exact Finset.sum_congr rfl fun a _ ↦ ENNReal.toReal_mul
    · intro a _
      exact ENNReal.mul_ne_top (p.apply_ne_top a) ((f a).apply_ne_top b)
  simp_rw [hbind, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ ↦ mul_assoc _ _ _

/-- Change-of-variables formula for expectation under `PMF.map`. -/
@[simp]
theorem pmfExpect_map {α β : Type*} [Fintype α] [Fintype β] (p : PMF α) (f : α → β)
    (g : β → ℝ) :
    pmfExpect (p.map f) g = pmfExpect p (fun a ↦ g (f a)) := by
  rw [← PMF.bind_pure_comp, pmfExpect_bind]
  simp

/-- Uniform probability mass function over a nonempty finite set `Ω`. -/
noncomputable def uniformFinsetPMF {α : Type*} [DecidableEq α] (Ω : Finset α)
    (hΩ : Ω.Nonempty) : PMF α :=
  PMF.ofFinset (fun a ↦ if a ∈ Ω then (Ω.card : ℝ≥0∞)⁻¹ else 0) Ω
    (by
      have hcard0 : (Ω.card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hΩ.card_pos.ne'
      have hcard_top : (Ω.card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top Ω.card
      have hcongr : ∑ a ∈ Ω, (if a ∈ Ω then (Ω.card : ℝ≥0∞)⁻¹ else 0) =
          ∑ _a ∈ Ω, (Ω.card : ℝ≥0∞)⁻¹ :=
        Finset.sum_congr rfl fun a ha ↦ by simp [ha]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, ENNReal.mul_inv_cancel hcard0 hcard_top])
    (fun a ha ↦ by simp [ha])

/-- Pointwise mass formula for `uniformFinsetPMF`. -/
@[simp]
theorem uniformFinsetPMF_apply {α : Type*} [DecidableEq α] (Ω : Finset α) (hΩ : Ω.Nonempty)
    (a : α) :
    uniformFinsetPMF Ω hΩ a = if a ∈ Ω then (Ω.card : ℝ≥0∞)⁻¹ else 0 := by
  rfl

/-- The support of `uniformFinsetPMF Ω hΩ` equals `Ω`. -/
@[simp]
theorem support_uniformFinsetPMF {α : Type*} [DecidableEq α] (Ω : Finset α)
    (hΩ : Ω.Nonempty) :
    (uniformFinsetPMF Ω hΩ).support = (Ω : Set α) := by
  ext a
  have hinv_ne : (Ω.card : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top Ω.card)
  rw [PMF.mem_support_iff, uniformFinsetPMF_apply]
  by_cases ha : a ∈ Ω <;> simp [ha, hinv_ne]

/-- Expectation under `uniformFinsetPMF Ω hΩ` equals the arithmetic mean over `Ω`. -/
theorem pmfExpect_uniformFinsetPMF {α : Type*} [Fintype α] [DecidableEq α] (Ω : Finset α)
    (hΩ : Ω.Nonempty) (g : α → ℝ) :
    pmfExpect (uniformFinsetPMF Ω hΩ) g = (∑ a ∈ Ω, g a) / Ω.card := by
  rw [pmfExpect_def]
  have hterm : ∀ a : α, ((uniformFinsetPMF Ω hΩ) a).toReal * g a =
      if a ∈ Ω then (Ω.card : ℝ)⁻¹ * g a else 0 := fun a ↦ by
    rw [uniformFinsetPMF_apply]
    by_cases ha : a ∈ Ω
    · simp [ha, ENNReal.toReal_inv]
    · simp [ha]
  have hfilt : Finset.univ.filter (· ∈ Ω) = Ω := by
    ext a; simp
  simp_rw [hterm]
  rw [← Finset.sum_filter, hfilt, ← Finset.mul_sum, inv_mul_eq_div]

/-- One step of `Stochastic-Greedy` on objective `F : Finset E → ℝ` with sample parameter `s` from
current subset `S`: draws a uniform subset `R` of size `min s |E \ S|` without replacement from
`E \ S` and adjoins a marginal-gain maximizer over `R` via `greedyPoolStep`. -/
noncomputable def stochasticGreedyStep {E : Type*} [Fintype E] [DecidableEq E]
    (F : Finset E → ℝ) (s : ℕ) (S : Finset E) : PMF (Finset E) :=
  let pool := Finset.univ \ S
  let r := min s pool.card
  (uniformFinsetPMF (pool.powersetCard r)
    (Finset.powersetCard_nonempty.mpr (Nat.min_le_right s pool.card))).map
    (fun R ↦ greedyPoolStep (fun i U ↦ F (insert i U)) R S)

/-- Definitional unfolding of `stochasticGreedyStep`. -/
theorem stochasticGreedyStep_def {E : Type*} [Fintype E] [DecidableEq E]
    (F : Finset E → ℝ) (s : ℕ) (S : Finset E) :
    stochasticGreedyStep F s S =
      (uniformFinsetPMF ((Finset.univ \ S).powersetCard (min s (Finset.univ \ S).card))
        (Finset.powersetCard_nonempty.mpr (Nat.min_le_right s _))).map
        (fun R ↦ greedyPoolStep (fun i U ↦ F (insert i U)) R S) := by rfl

/-- Zero-sample `Stochastic-Greedy` step fixes the current subset `S`. -/
@[simp]
theorem stochasticGreedyStep_zero {E : Type*} [Fintype E] [DecidableEq E]
    (F : Finset E → ℝ) (S : Finset E) :
    stochasticGreedyStep F 0 S = PMF.pure S := by
  ext T
  rw [stochasticGreedyStep_def]
  simp only [Nat.zero_min, Finset.powersetCard_zero, PMF.map_apply, uniformFinsetPMF_apply,
    Finset.mem_singleton, Finset.card_singleton, Nat.cast_one, inv_one, PMF.pure_apply]
  rw [tsum_eq_single ∅]
  · simp [greedyPoolStep_of_empty]
  · intro R hR
    simp [hR]

/-- `Stochastic-Greedy` step on the full ground set `Finset.univ` is stationary. -/
@[simp]
theorem stochasticGreedyStep_univ {E : Type*} [Fintype E] [DecidableEq E]
    (F : Finset E → ℝ) (s : ℕ) :
    stochasticGreedyStep F s Finset.univ = PMF.pure Finset.univ := by
  ext T
  rw [stochasticGreedyStep_def]
  simp only [Finset.sdiff_self, Finset.card_empty, Nat.min_zero,
    Finset.powersetCard_zero, PMF.map_apply, uniformFinsetPMF_apply, Finset.mem_singleton,
    Finset.card_singleton, Nat.cast_one, inv_one, PMF.pure_apply]
  rw [tsum_eq_single ∅]
  · simp [greedyPoolStep_of_empty]
  · intro R hR
    simp [hR]

/-- Every subset in the support of `stochasticGreedyStep F s S` contains `S`. -/
theorem subset_of_mem_support_stochasticGreedyStep {E : Type*} [Fintype E] [DecidableEq E]
    {F : Finset E → ℝ} {s : ℕ} {S S' : Finset E}
    (hS' : S' ∈ (stochasticGreedyStep F s S).support) :
    S ⊆ S' := by
  rw [stochasticGreedyStep_def, PMF.mem_support_map_iff] at hS'
  rcases hS' with ⟨R, _, rfl⟩
  exact subset_greedyPoolStep _ R S

/-- Every subset in the support of `stochasticGreedyStep F s S` has cardinality at most
`S.card + 1`. -/
theorem card_le_of_mem_support_stochasticGreedyStep {E : Type*} [Fintype E] [DecidableEq E]
    {F : Finset E → ℝ} {s : ℕ} {S S' : Finset E}
    (hS' : S' ∈ (stochasticGreedyStep F s S).support) :
    S'.card ≤ S.card + 1 := by
  rw [stochasticGreedyStep_def, PMF.mem_support_map_iff] at hS'
  rcases hS' with ⟨R, _, rfl⟩
  exact card_greedyPoolStep_le _ R S

/-- Distribution of the subset returned after `k` iterations of `Stochastic-Greedy` starting from
`∅` with sample size parameter `s`. -/
noncomputable def stochasticGreedyPMF {E : Type*} [Fintype E] [DecidableEq E]
    (F : Finset E → ℝ) (s : ℕ) : ℕ → PMF (Finset E)
  | 0 => PMF.pure ∅
  | t + 1 => (stochasticGreedyPMF F s t).bind (stochasticGreedyStep F s)

/-- Zeroth iterate of `stochasticGreedyPMF` is the point mass at `∅`. -/
@[simp]
theorem stochasticGreedyPMF_zero {E : Type*} [Fintype E] [DecidableEq E]
    (F : Finset E → ℝ) (s : ℕ) :
    stochasticGreedyPMF F s 0 = PMF.pure ∅ := by rfl

/-- Successor recurrence for `stochasticGreedyPMF`. -/
@[simp]
theorem stochasticGreedyPMF_succ {E : Type*} [Fintype E] [DecidableEq E]
    (F : Finset E → ℝ) (s t : ℕ) :
    stochasticGreedyPMF F s (t + 1) =
      (stochasticGreedyPMF F s t).bind (stochasticGreedyStep F s) := by rfl

/-- Every subset in the support of `stochasticGreedyPMF F s k` has cardinality at most `k`. -/
theorem card_le_of_mem_support_stochasticGreedyPMF {E : Type*} [Fintype E] [DecidableEq E]
    {F : Finset E → ℝ} {s k : ℕ} {S : Finset E}
    (hS : S ∈ (stochasticGreedyPMF F s k).support) :
    S.card ≤ k := by
  induction k generalizing S with
  | zero =>
    rw [stochasticGreedyPMF_zero, PMF.mem_support_pure_iff] at hS
    simp [hS]
  | succ t ih =>
    rw [stochasticGreedyPMF_succ, PMF.mem_support_bind_iff] at hS
    rcases hS with ⟨U, hU, hSU⟩
    exact (card_le_of_mem_support_stochasticGreedyStep hSU).trans (Nat.add_le_add_right (ih hU) 1)

/-- Every state reachable at iteration `t ≤ k` extends to a state in the support at iteration
`k`. -/
theorem exists_superset_mem_support_stochasticGreedyPMF {E : Type*} [Fintype E] [DecidableEq E]
    {F : Finset E → ℝ} {s t k : ℕ} (htk : t ≤ k) {S : Finset E}
    (hS : S ∈ (stochasticGreedyPMF F s t).support) :
    ∃ S' ∈ (stochasticGreedyPMF F s k).support, S ⊆ S' := by
  induction k, htk using Nat.le_induction with
  | base => exact ⟨S, hS, subset_rfl⟩
  | succ m _ ih =>
    rcases ih with ⟨U, hU, hSU⟩
    rcases (stochasticGreedyStep F s U).support_nonempty with ⟨W, hW⟩
    refine ⟨W, ?_, hSU.trans (subset_of_mem_support_stochasticGreedyStep hW)⟩
    rw [stochasticGreedyPMF_succ, PMF.mem_support_bind_iff]
    exact ⟨U, hU, hW⟩

/-! ### 2. Uniform Subset-Sampling Hit Probability and Single-Step Expected Gain -/

private theorem exp_convex_comb {a b t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.exp ((1 - t) * a + t * b) ≤ (1 - t) * Real.exp a + t * Real.exp b := by
  let z := (1 - t) * a + t * b
  have h1 : a - z + 1 ≤ Real.exp (a - z) := Real.add_one_le_exp (a - z)
  have h2 : b - z + 1 ≤ Real.exp (b - z) := Real.add_one_le_exp (b - z)
  have hcomb : 1 ≤ (1 - t) * Real.exp (a - z) + t * Real.exp (b - z) := by
    have hlin : (1 - t) * (a - z + 1) + t * (b - z + 1) = 1 := by
      dsimp [z]; ring
    nlinarith
  have hmul := mul_le_mul_of_nonneg_right hcomb (Real.exp_pos z).le
  calc Real.exp z
      = 1 * Real.exp z := (one_mul _).symm
    _ ≤ ((1 - t) * Real.exp (a - z) + t * Real.exp (b - z)) * Real.exp z := hmul
    _ = (1 - t) * (Real.exp (a - z) * Real.exp z) +
          t * (Real.exp (b - z) * Real.exp z) := by ring
    _ = (1 - t) * Real.exp a + t * Real.exp b := by
          rw [← Real.exp_add, ← Real.exp_add, sub_add_cancel, sub_add_cancel]

private theorem one_sub_exp_div_anti {c x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    (1 - Real.exp (-c * y)) / y ≤ (1 - Real.exp (-c * x)) / x := by
  have hy : 0 < y := hx.trans_le hxy
  let t : ℝ := x / y
  have ht0 : 0 ≤ t := div_nonneg hx.le hy.le
  have ht1 : t ≤ 1 := (div_le_one hy).mpr hxy
  have hconv := exp_convex_comb (a := 0) (b := -c * y) ht0 ht1
  have harg : (1 - t) * 0 + t * (-c * y) = -c * x := by
    dsimp [t]
    field_simp [hy.ne']
    ring
  rw [harg, Real.exp_zero] at hconv
  rw [div_le_div_iff₀ hy hx]
  have hmul := mul_le_mul_of_nonneg_right hconv hy.le
  have hrhs : ((1 - t) * 1 + t * Real.exp (-c * y)) * y = y - x + x * Real.exp (-c * y) := by
    dsimp [t]
    field_simp [hy.ne']
  nlinarith

private theorem one_sub_exp_sub_eps_le {γ ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    1 - Real.exp (-γ) - ε ≤ 1 - Real.exp (-γ * (1 - ε)) := by
  have hconv := exp_convex_comb (a := -γ) (b := 0) hε0 hε1
  have harg : (1 - ε) * (-γ) + ε * 0 = -γ * (1 - ε) := by ring
  rw [harg, Real.exp_zero] at hconv
  have hpos : 0 ≤ ε * Real.exp (-γ) := mul_nonneg hε0 (Real.exp_nonneg _)
  linarith

/-- Falling-factorial binomial miss inequality: for `a ≤ b` and `r ≤ b`, the fraction
`choose (b - a) r / choose b r` of `r`-subsets of a `b`-element pool missing an `a`-element target
is at most `(1 - a / b) ^ r`. -/
theorem choose_sub_div_choose_le_pow {a b r : ℕ} (hab : a ≤ b) (hrb : r ≤ b) :
    (Nat.choose (b - a) r : ℝ) / Nat.choose b r ≤ (1 - (a : ℝ) / b) ^ r := by
  have h1mr_nonneg : 0 ≤ 1 - (a : ℝ) / b := by
    by_cases hb0 : b = 0
    · simp [hb0]
    · have hbpos : (0 : ℝ) < b := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hb0)
      exact sub_nonneg.mpr ((div_le_one hbpos).mpr (Nat.cast_le.mpr hab))
  induction r with
  | zero => simp
  | succ m ih =>
    have hmb : m ≤ b := Nat.le_of_succ_le hrb
    by_cases hmba : m < b - a
    · have hm_lt_b : m < b := Nat.lt_of_lt_of_le hmba (Nat.sub_le b a)
      have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hm_lt_b)
      have hbm_pos : (0 : ℝ) < (b - m : ℕ) :=
        Nat.cast_pos.mpr (Nat.sub_pos_of_lt hm_lt_b)
      have h_num : ((Nat.choose (b - a) (m + 1) : ℕ) : ℝ) * (m + 1 : ℝ) =
          (Nat.choose (b - a) m : ℝ) * ((b - a - m : ℕ) : ℝ) := by
        exact_mod_cast Nat.choose_succ_right_eq (b - a) m
      have h_den : ((Nat.choose b (m + 1) : ℕ) : ℝ) * (m + 1 : ℝ) =
          (Nat.choose b m : ℝ) * ((b - m : ℕ) : ℝ) := by
        exact_mod_cast Nat.choose_succ_right_eq b m
      have hm1_pos : (0 : ℝ) < m + 1 := by positivity
      have hchoose_bm_pos : (0 : ℝ) < Nat.choose b m :=
        Nat.cast_pos.mpr (Nat.choose_pos hmb)
      have hchoose_bm1_pos : (0 : ℝ) < Nat.choose b (m + 1) :=
        Nat.cast_pos.mpr (Nat.choose_pos hrb)
      have hratio : (Nat.choose (b - a) (m + 1) : ℝ) / Nat.choose b (m + 1) =
          ((Nat.choose (b - a) m : ℝ) / Nat.choose b m) *
            (((b - a - m : ℕ) : ℝ) / ((b - m : ℕ) : ℝ)) := by
        rw [div_mul_div_comm,
          div_eq_div_iff hchoose_bm1_pos.ne' (mul_pos hchoose_bm_pos hbm_pos).ne']
        apply mul_right_cancel₀ hm1_pos.ne'
        calc (Nat.choose (b - a) (m + 1) : ℝ) * ((Nat.choose b m : ℝ) * ((b - m : ℕ) : ℝ)) *
              (m + 1 : ℝ)
            = ((Nat.choose (b - a) (m + 1) : ℝ) * (m + 1 : ℝ)) *
                ((Nat.choose b m : ℝ) * ((b - m : ℕ) : ℝ)) := by ring
          _ = ((Nat.choose (b - a) m : ℝ) * ((b - a - m : ℕ) : ℝ)) *
                ((Nat.choose b (m + 1) : ℝ) * (m + 1 : ℝ)) := by rw [h_num, h_den]
          _ = (Nat.choose (b - a) m : ℝ) * ((b - a - m : ℕ) : ℝ) *
                (Nat.choose b (m + 1) : ℝ) * (m + 1 : ℝ) := by ring
      have hstep : (((b - a - m : ℕ) : ℝ) / ((b - m : ℕ) : ℝ)) ≤ 1 - (a : ℝ) / b := by
        have hcast1 : ((b - a - m : ℕ) : ℝ) = (b : ℝ) - a - m := by
          have ham : a + m ≤ b := by omega
          rw [Nat.sub_sub, Nat.cast_sub ham, Nat.cast_add]
          ring
        have hcast2 : ((b - m : ℕ) : ℝ) = (b : ℝ) - m := Nat.cast_sub hmb
        rw [hcast1, hcast2]
        have hbm_pos' : (0 : ℝ) < (b : ℝ) - m := by simpa [hcast2] using hbm_pos
        have hrhs : 1 - (a : ℝ) / b = ((b : ℝ) - a) / b := by
          field_simp [hb_pos.ne']
        rw [hrhs, div_le_div_iff₀ hbm_pos' hb_pos]
        have ha_nonneg : (0 : ℝ) ≤ a := Nat.cast_nonneg a
        have hm_nonneg : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        nlinarith
      have hstep_nonneg : 0 ≤ (((b - a - m : ℕ) : ℝ) / ((b - m : ℕ) : ℝ)) := by positivity
      rw [hratio, pow_succ]
      exact mul_le_mul (ih hmb) hstep hstep_nonneg (pow_nonneg h1mr_nonneg m)
    · have hzero : Nat.choose (b - a) (m + 1) = 0 :=
        Nat.choose_eq_zero_of_lt (Nat.lt_succ_of_le (not_lt.mp hmba))
      simp only [hzero, Nat.cast_zero, zero_div]
      exact pow_nonneg h1mr_nonneg (m + 1)

/-- For any nonempty target subset `A ⊆ pool` on a finite ground type `E` and any sample parameter
`s : ℕ`, the fraction of `min s pool.card`-element subsets `R` of `pool` that intersect `A` is at
least `1 - exp(- s * |A| / |E|)`. -/
theorem powersetCard_hit_prob_ge {E : Type*} [Fintype E] [DecidableEq E]
    {pool A : Finset E} (hApool : A ⊆ pool) (hA : A.Nonempty) (s : ℕ) :
    1 - Real.exp (-(s : ℝ) * A.card / Fintype.card E) ≤
      (((pool.powersetCard (min s pool.card)).filter (fun R ↦ (R ∩ A).Nonempty)).card : ℝ) /
        ((pool.powersetCard (min s pool.card)).card : ℝ) := by
  let r := min s pool.card
  let Ω := pool.powersetCard r
  have hr_le : r ≤ pool.card := Nat.min_le_right s pool.card
  have hΩ_pos : (0 : ℝ) < Ω.card := by
    rw [Finset.card_powersetCard]
    exact Nat.cast_pos.mpr (Nat.choose_pos hr_le)
  have hn_pos : (0 : ℝ) < Fintype.card E := by
    have hcard : 0 < Fintype.card E :=
      lt_of_lt_of_le hA.card_pos (Finset.card_le_univ A)
    exact Nat.cast_pos.mpr hcard
  have hmiss_eq : Ω.filter (fun R ↦ ¬ (R ∩ A).Nonempty) = (pool \ A).powersetCard r := by
    ext R
    simp only [Ω, Finset.mem_filter, Finset.mem_powersetCard, Finset.not_nonempty_iff_eq_empty,
      ← Finset.disjoint_iff_inter_eq_empty, Finset.subset_sdiff]
    tauto
  have hpart : ((Ω.filter (fun R ↦ (R ∩ A).Nonempty)).card : ℝ) +
      (((pool \ A).powersetCard r).card : ℝ) = (Ω.card : ℝ) := by
    rw [← hmiss_eq]
    exact_mod_cast Ω.card_filter_add_card_filter_not (fun R ↦ (R ∩ A).Nonempty)
  have hhit_eq : (((Ω.filter (fun R ↦ (R ∩ A).Nonempty)).card : ℝ) / (Ω.card : ℝ)) =
      1 - (((pool \ A).powersetCard r).card : ℝ) / (Ω.card : ℝ) := by
    field_simp [hΩ_pos.ne']
    linarith
  rw [hhit_eq]
  refine sub_le_sub_left ?_ 1
  rw [Finset.card_powersetCard, Finset.card_powersetCard, Finset.card_sdiff_of_subset hApool]
  by_cases hsp : s ≤ pool.card
  · have hr_eq : r = s := Nat.min_eq_left hsp
    rw [hr_eq]
    have h1 := choose_sub_div_choose_le_pow (Finset.card_le_card hApool) hsp
    have hpool_pos : (0 : ℝ) < pool.card :=
      Nat.cast_pos.mpr (lt_of_lt_of_le hA.card_pos (Finset.card_le_card hApool))
    have hpool_le_n : (pool.card : ℝ) ≤ Fintype.card E :=
      Nat.cast_le.mpr (Finset.card_le_univ pool)
    have hdiv_le : (A.card : ℝ) / Fintype.card E ≤ (A.card : ℝ) / pool.card :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) hpool_pos hpool_le_n
    have hbase_nonneg : 0 ≤ 1 - (A.card : ℝ) / pool.card :=
      sub_nonneg.mpr ((div_le_one hpool_pos).mpr (Nat.cast_le.mpr (Finset.card_le_card hApool)))
    have h2 : (1 - (A.card : ℝ) / pool.card) ^ s ≤ (1 - (A.card : ℝ) / Fintype.card E) ^ s :=
      pow_le_pow_left₀ hbase_nonneg (by linarith) s
    have hbase_n_nonneg : 0 ≤ 1 - (A.card : ℝ) / Fintype.card E :=
      sub_nonneg.mpr ((div_le_one hn_pos).mpr (Nat.cast_le.mpr (Finset.card_le_univ A)))
    have hexp1 : 1 - (A.card : ℝ) / Fintype.card E ≤
        Real.exp (-(A.card : ℝ) / Fintype.card E) := by
      have h := Real.add_one_le_exp (-(A.card : ℝ) / Fintype.card E)
      have hneg : -(A.card : ℝ) / Fintype.card E + 1 = 1 - (A.card : ℝ) / Fintype.card E := by
        ring
      linarith
    have h3 : (1 - (A.card : ℝ) / Fintype.card E) ^ s ≤
        Real.exp (-(s : ℝ) * A.card / Fintype.card E) := by
      calc (1 - (A.card : ℝ) / Fintype.card E) ^ s
          ≤ (Real.exp (-(A.card : ℝ) / Fintype.card E)) ^ s :=
            pow_le_pow_left₀ hbase_n_nonneg hexp1 s
        _ = Real.exp ((s : ℝ) * (-(A.card : ℝ) / Fintype.card E)) :=
            (Real.exp_nat_mul _ s).symm
        _ = Real.exp (-(s : ℝ) * A.card / Fintype.card E) := by ring_nf
    exact (h1.trans h2).trans h3
  · have hr_eq : r = pool.card := Nat.min_eq_right (le_of_not_ge hsp)
    rw [hr_eq]
    have hlt : pool.card - A.card < pool.card :=
      Nat.sub_lt (lt_of_lt_of_le hA.card_pos (Finset.card_le_card hApool)) hA.card_pos
    rw [Nat.choose_eq_zero_of_lt hlt]
    simp only [Nat.cast_zero, zero_div]
    exact Real.exp_nonneg _

private theorem sum_powersetCard_sum_eq {E : Type*} {A : Finset E}
    (hA : A.Nonempty) {m : ℕ} (hm : 1 ≤ m) (w : E → ℝ) :
    ∑ U ∈ A.powersetCard m, (∑ i ∈ U, w i) / (m : ℝ) =
      ((A.powersetCard m).card : ℝ) * ((∑ i ∈ A, w i) / A.card) := by
  classical
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hm)
  have hA_pos : (0 : ℝ) < A.card := Nat.cast_pos.mpr hA.card_pos
  have hdouble : ∑ U ∈ A.powersetCard m, ∑ i ∈ U, w i =
      (Nat.choose (A.card - 1) (m - 1) : ℝ) * ∑ i ∈ A, w i := by
    have hsub : ∀ U ∈ A.powersetCard m,
        ∑ i ∈ U, w i = ∑ i ∈ A, if i ∈ U then w i else 0 := by
      intro U hU
      have hUA : U ⊆ A := (Finset.mem_powersetCard.mp hU).1
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hUA]
    rw [Finset.sum_congr rfl hsub, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hfeq : (A.powersetCard m).filter (fun U ↦ i ∈ U) =
        (A.powersetCard m).filter (fun U ↦ ({i} : Finset E) ⊆ U) := by
      ext U
      simp [Finset.singleton_subset_iff]
    rw [hfeq, Finset.card_filter_powersetCard_subset {i} A m
      (Finset.singleton_subset_iff.mpr hi) (by simpa using hm)]
    simp
  have hchoose_id : (A.card : ℝ) * (Nat.choose (A.card - 1) (m - 1) : ℝ) =
      ((A.powersetCard m).card : ℝ) * (m : ℝ) := by
    rw [Finset.card_powersetCard]
    have hnat : A.card * Nat.choose (A.card - 1) (m - 1) = Nat.choose A.card m * m := by
      have ha1 : A.card - 1 + 1 = A.card := Nat.sub_add_cancel hA.card_pos
      have hm1 : m - 1 + 1 = m := Nat.sub_add_cancel hm
      have h := Nat.add_one_mul_choose_eq (A.card - 1) (m - 1)
      rwa [ha1, hm1] at h
    exact_mod_cast hnat
  rw [← Finset.sum_div, hdouble]
  rw [div_eq_iff hm_pos.ne']
  calc (Nat.choose (A.card - 1) (m - 1) : ℝ) * ∑ i ∈ A, w i
      = ((A.card : ℝ) * (Nat.choose (A.card - 1) (m - 1) : ℝ)) *
          ((∑ i ∈ A, w i) / A.card) := by
        field_simp [hA_pos.ne']
    _ = ((A.powersetCard m).card : ℝ) * (m : ℝ) * ((∑ i ∈ A, w i) / A.card) := by
        rw [hchoose_id]
    _ = ((A.powersetCard m).card : ℝ) * ((∑ i ∈ A, w i) / A.card) * (m : ℝ) := by ring

private theorem sum_powersetCard_inter_card_eq {E : Type*} [DecidableEq E]
    {pool A : Finset E} (hApool : A ⊆ pool) (hA : A.Nonempty) {r m : ℕ}
    (hm1 : 1 ≤ m) (hmr : m ≤ r) (w : E → ℝ) :
    ∑ R ∈ (pool.powersetCard r).filter (fun R ↦ (R ∩ A).card = m),
        (∑ i ∈ R ∩ A, w i) / (m : ℝ) =
      (((pool.powersetCard r).filter (fun R ↦ (R ∩ A).card = m)).card : ℝ) *
        ((∑ i ∈ A, w i) / A.card) := by
  let Ωm := (pool.powersetCard r).filter (fun R ↦ (R ∩ A).card = m)
  let P := A.powersetCard m ×ˢ (pool \ A).powersetCard (r - m)
  have hbij_fwd : ∀ p ∈ P, p.1 ∪ p.2 ∈ Ωm ∧ (p.1 ∪ p.2) ∩ A = p.1 ∧ (p.1 ∪ p.2) \ A = p.2 := by
    intro p hp
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    rcases Finset.mem_powersetCard.mp hp1 with ⟨hU_sub, hU_card⟩
    rcases Finset.mem_powersetCard.mp hp2 with ⟨hV_sub, hV_card⟩
    have hVA_disj : Disjoint p.2 A :=
      Disjoint.mono_left hV_sub disjoint_sdiff_self_left
    have hUV_disj : Disjoint p.1 p.2 :=
      Disjoint.symm (Disjoint.mono_right hU_sub hVA_disj)
    have hinter : (p.1 ∪ p.2) ∩ A = p.1 := by
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hU_sub,
        Finset.disjoint_iff_inter_eq_empty.mp hVA_disj, Finset.union_empty]
    have hsdiff : (p.1 ∪ p.2) \ A = p.2 := by
      rw [Finset.union_sdiff_distrib, Finset.sdiff_eq_empty_iff_subset.mpr hU_sub,
        Finset.empty_union, Finset.sdiff_eq_self_of_disjoint hVA_disj]
    have hmem : p.1 ∪ p.2 ∈ Ωm := by
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.union_subset (hU_sub.trans hApool) (hV_sub.trans Finset.sdiff_subset), ?_⟩,
        by rw [hinter, hU_card]⟩
      rw [Finset.card_union_of_disjoint hUV_disj, hU_card, hV_card, Nat.add_sub_of_le hmr]
    exact ⟨hmem, hinter, hsdiff⟩
  have hbij_bwd : ∀ R ∈ Ωm, (R ∩ A, R \ A) ∈ P := by
    intro R hR
    rcases Finset.mem_filter.mp hR with ⟨hRp, hR_inter⟩
    rcases Finset.mem_powersetCard.mp hRp with ⟨hR_sub, hR_card⟩
    rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard]
    refine ⟨⟨Finset.inter_subset_right, hR_inter⟩,
      ⟨Finset.sdiff_subset_sdiff hR_sub subset_rfl, ?_⟩⟩
    have hunion : (R ∩ A) ∪ (R \ A) = R := by rw [Finset.union_comm, Finset.sdiff_union_inter]
    have hdisj : Disjoint (R ∩ A) (R \ A) := (Finset.disjoint_sdiff_inter R A).symm
    have hcard_eq : (R ∩ A).card + (R \ A).card = R.card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    change (R \ A).card = r - m
    omega
  have hsum_eq : ∑ R ∈ Ωm, (∑ i ∈ R ∩ A, w i) / (m : ℝ) =
      ∑ p ∈ P, (∑ i ∈ p.1, w i) / (m : ℝ) := by
    symm
    refine Finset.sum_nbij' (fun p ↦ p.1 ∪ p.2) (fun R ↦ (R ∩ A, R \ A))
      (fun p hp ↦ (hbij_fwd p hp).1) hbij_bwd
      (fun p hp ↦ Prod.ext (hbij_fwd p hp).2.1 (hbij_fwd p hp).2.2)
      (fun R _ ↦ by dsimp only; rw [Finset.union_comm, Finset.sdiff_union_inter])
      (fun p hp ↦ by rw [(hbij_fwd p hp).2.1])
  have hcard_eq : Ωm.card = P.card := by
    symm
    exact Finset.card_nbij' (fun p ↦ p.1 ∪ p.2) (fun R ↦ (R ∩ A, R \ A))
      (fun p hp ↦ (hbij_fwd p hp).1) hbij_bwd
      (fun p hp ↦ Prod.ext (hbij_fwd p hp).2.1 (hbij_fwd p hp).2.2)
      (fun R _ ↦ by dsimp only; rw [Finset.union_comm, Finset.sdiff_union_inter])
  change ∑ R ∈ Ωm, (∑ i ∈ R ∩ A, w i) / (m : ℝ) =
    (Ωm.card : ℝ) * ((∑ i ∈ A, w i) / A.card)
  rw [hsum_eq, hcard_eq]
  simp only [P, Finset.sum_product, Finset.card_product, Nat.cast_mul]
  calc ∑ U ∈ A.powersetCard m,
        ∑ _V ∈ (pool \ A).powersetCard (r - m), (∑ i ∈ U, w i) / (m : ℝ)
      = ∑ U ∈ A.powersetCard m,
          (((pool \ A).powersetCard (r - m)).card : ℝ) * ((∑ i ∈ U, w i) / (m : ℝ)) := by
        refine Finset.sum_congr rfl fun U _ ↦ ?_
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = (((pool \ A).powersetCard (r - m)).card : ℝ) *
          ∑ U ∈ A.powersetCard m, (∑ i ∈ U, w i) / (m : ℝ) := by
        rw [← Finset.mul_sum]
    _ = (((pool \ A).powersetCard (r - m)).card : ℝ) *
          (((A.powersetCard m).card : ℝ) * ((∑ i ∈ A, w i) / A.card)) := by
        rw [sum_powersetCard_sum_eq hA hm1 w]
    _ = ((A.powersetCard m).card : ℝ) * (((pool \ A).powersetCard (r - m)).card : ℝ) *
          ((∑ i ∈ A, w i) / A.card) := by ring

private theorem sum_powersetCard_inter_avg {E : Type*} [DecidableEq E]
    {pool A : Finset E} (hApool : A ⊆ pool) (hA : A.Nonempty) (r : ℕ) (w : E → ℝ) :
    ∑ R ∈ (pool.powersetCard r).filter (fun R ↦ (R ∩ A).Nonempty),
        (∑ i ∈ R ∩ A, w i) / (R ∩ A).card =
      (((pool.powersetCard r).filter (fun R ↦ (R ∩ A).Nonempty)).card : ℝ) *
        ((∑ i ∈ A, w i) / A.card) := by
  let Ωhit := (pool.powersetCard r).filter (fun R ↦ (R ∩ A).Nonempty)
  let Ωm := fun m : ℕ ↦ (pool.powersetCard r).filter (fun R ↦ (R ∩ A).card = m)
  have hbiUnion : Ωhit = (Finset.Icc 1 r).biUnion Ωm := by
    ext R
    simp only [Ωhit, Ωm, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Icc,
      Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨hRsub, hRcard⟩, hRne⟩
      refine ⟨(R ∩ A).card, ⟨hRne.card_pos, ?_⟩, ⟨hRsub, hRcard⟩, rfl⟩
      exact (Finset.card_le_card Finset.inter_subset_left).trans_eq hRcard
    · rintro ⟨m, ⟨hm1, _⟩, ⟨hRsub, hRcard⟩, hm_eq⟩
      refine ⟨⟨hRsub, hRcard⟩, Finset.card_pos.mp ?_⟩
      omega
  have hdisj : ((Finset.Icc 1 r : Finset ℕ) : Set ℕ).PairwiseDisjoint Ωm := by
    intro m₁ _ m₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro R hR1 hR2
    exact hne ((Finset.mem_filter.mp hR1).2.symm.trans (Finset.mem_filter.mp hR2).2)
  change ∑ R ∈ Ωhit, (∑ i ∈ R ∩ A, w i) / (R ∩ A).card =
    (Ωhit.card : ℝ) * ((∑ i ∈ A, w i) / A.card)
  rw [hbiUnion, Finset.sum_biUnion hdisj, Finset.card_biUnion hdisj, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rcases Finset.mem_Icc.mp hm with ⟨hm1, hmr⟩
  have hcongr : ∑ R ∈ Ωm m, (∑ i ∈ R ∩ A, w i) / ((R ∩ A).card : ℝ) =
      ∑ R ∈ Ωm m, (∑ i ∈ R ∩ A, w i) / (m : ℝ) :=
    Finset.sum_congr rfl fun R hR ↦ by rw [(Finset.mem_filter.mp hR).2]
  rw [hcongr]
  exact sum_powersetCard_inter_card_eq hApool hA hm1 hmr w

/-- Single-step expected marginal gain of `stochasticGreedyStep F s S` for any monotone set
function `F`, sample parameter `s`, budget `k`, and target `T` with `|T| ≤ k`. -/
theorem stochasticGreedyStep_gain_ge_exp {E : Type*} [Fintype E] [DecidableEq E]
    {F : Finset E → ℝ} (hm : Monotone F) {k : ℕ} (s : ℕ) (S : Finset E)
    {T : Finset E} (hTk : T.card ≤ k) :
    (1 - Real.exp (-(s : ℝ) * k / Fintype.card E)) / k *
        (∑ i ∈ T \ S, marginalReturn F i S) ≤
      pmfExpect (stochasticGreedyStep F s S) F - F S := by
  have hgain_nonneg : 0 ≤ pmfExpect (stochasticGreedyStep F s S) F - F S := by
    rw [← pmfExpect_const (stochasticGreedyStep F s S) (F S), ← pmfExpect_sub]
    exact pmfExpect_nonneg fun S' hS' ↦
      sub_nonneg.mpr (hm (subset_of_mem_support_stochasticGreedyStep hS'))
  let A := T \ S
  by_cases hA : A.Nonempty
  · let pool := Finset.univ \ S
    let r := min s pool.card
    let Ω := pool.powersetCard r
    have hApool : A ⊆ pool := Finset.sdiff_subset_sdiff (Finset.subset_univ T) subset_rfl
    have hΩne : Ω.Nonempty := Finset.powersetCard_nonempty.mpr (Nat.min_le_right s pool.card)
    have hΩ_pos : (0 : ℝ) < Ω.card := Nat.cast_pos.mpr hΩne.card_pos
    have hexp_eq : pmfExpect (stochasticGreedyStep F s S) F - F S =
        (∑ R ∈ Ω, (F (greedyPoolStep (fun i U ↦ F (insert i U)) R S) - F S)) / Ω.card := by
      rw [← pmfExpect_const (stochasticGreedyStep F s S) (F S), ← pmfExpect_sub,
        stochasticGreedyStep_def, pmfExpect_map]
      simp only [pmfExpect_sub, pmfExpect_const]
      rw [pmfExpect_uniformFinsetPMF]
      simp_rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, sub_div,
        mul_div_cancel_left₀ _ hΩ_pos.ne']
      rfl
    let Ωhit := Ω.filter (fun R ↦ (R ∩ A).Nonempty)
    have hsum_ge : ∑ R ∈ Ωhit, (∑ i ∈ R ∩ A, marginalReturn F i S) / (R ∩ A).card ≤
        ∑ R ∈ Ω, (F (greedyPoolStep (fun i U ↦ F (insert i U)) R S) - F S) := by
      rw [← Finset.sum_filter_add_sum_filter_not Ω (fun R ↦ (R ∩ A).Nonempty)]
      have h1 : ∑ R ∈ Ωhit, (∑ i ∈ R ∩ A, marginalReturn F i S) / (R ∩ A).card ≤
          ∑ R ∈ Ωhit, (F (greedyPoolStep (fun i U ↦ F (insert i U)) R S) - F S) := by
        refine Finset.sum_le_sum fun R hR ↦ ?_
        have hRhit : (R ∩ A).Nonempty := (Finset.mem_filter.mp hR).2
        have hRne : R.Nonempty := hRhit.mono Finset.inter_subset_left
        obtain ⟨m, _, heq, hmax⟩ :=
          exists_mem_greedyPoolStep (score := fun i U ↦ F (insert i U)) (S := S) hRne
        have hcard_pos : (0 : ℝ) < (R ∩ A).card := Nat.cast_pos.mpr hRhit.card_pos
        rw [div_le_iff₀ hcard_pos]
        calc ∑ i ∈ R ∩ A, marginalReturn F i S
            ≤ ∑ _i ∈ R ∩ A, (F (greedyPoolStep (fun i U ↦ F (insert i U)) R S) - F S) := by
              refine Finset.sum_le_sum fun i hi ↦ ?_
              rw [marginalReturn_def, heq]
              exact sub_le_sub_right (hmax i (Finset.mem_of_mem_inter_left hi)) _
          _ = (F (greedyPoolStep (fun i U ↦ F (insert i U)) R S) - F S) * (R ∩ A).card := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      have h2 : 0 ≤ ∑ R ∈ Ω.filter (fun R ↦ ¬ (R ∩ A).Nonempty),
          (F (greedyPoolStep (fun i U ↦ F (insert i U)) R S) - F S) :=
        Finset.sum_nonneg fun R _ ↦ sub_nonneg.mpr (hm (subset_greedyPoolStep _ R S))
      linarith
    have havg := sum_powersetCard_inter_avg hApool hA r (fun i ↦ marginalReturn F i S)
    have hstep1 : ((Ωhit.card : ℝ) / Ω.card) * ((∑ i ∈ A, marginalReturn F i S) / A.card) ≤
        pmfExpect (stochasticGreedyStep F s S) F - F S := by
      rw [hexp_eq]
      have hdiv := div_le_div_of_nonneg_right hsum_ge hΩ_pos.le
      rw [havg] at hdiv
      calc ((Ωhit.card : ℝ) / Ω.card) * ((∑ i ∈ A, marginalReturn F i S) / A.card)
          = ((Ωhit.card : ℝ) * ((∑ i ∈ A, marginalReturn F i S) / A.card)) / Ω.card :=
            div_mul_eq_mul_div _ _ _
        _ ≤ _ := hdiv
    have hsum_mr_nonneg : 0 ≤ ∑ i ∈ A, marginalReturn F i S :=
      Finset.sum_nonneg fun i _ ↦ hm.marginalReturn_nonneg i S
    have hA_pos : (0 : ℝ) < A.card := Nat.cast_pos.mpr hA.card_pos
    have hAk : (A.card : ℝ) ≤ k :=
      Nat.cast_le.mpr ((Finset.card_le_card Finset.sdiff_subset).trans hTk)
    have hhit := powersetCard_hit_prob_ge hApool hA s
    have hstep2 : ((1 - Real.exp (-(s : ℝ) * A.card / Fintype.card E)) / A.card) *
        (∑ i ∈ A, marginalReturn F i S) ≤
        ((Ωhit.card : ℝ) / Ω.card) * ((∑ i ∈ A, marginalReturn F i S) / A.card) := by
      have hmul := mul_le_mul_of_nonneg_right hhit (div_nonneg hsum_mr_nonneg hA_pos.le)
      calc ((1 - Real.exp (-(s : ℝ) * A.card / Fintype.card E)) / A.card) *
            (∑ i ∈ A, marginalReturn F i S)
          = (1 - Real.exp (-(s : ℝ) * A.card / Fintype.card E)) *
              ((∑ i ∈ A, marginalReturn F i S) / A.card) := by ring
        _ ≤ ((Ωhit.card : ℝ) / Ω.card) * ((∑ i ∈ A, marginalReturn F i S) / A.card) := hmul
    have hanti : (1 - Real.exp (-(s : ℝ) * k / Fintype.card E)) / k ≤
        (1 - Real.exp (-(s : ℝ) * A.card / Fintype.card E)) / A.card := by
      have h := one_sub_exp_div_anti (c := (s : ℝ) / Fintype.card E) hA_pos hAk
      have e1 : -((s : ℝ) / Fintype.card E) * k = -(s : ℝ) * k / Fintype.card E := by ring
      have e2 : -((s : ℝ) / Fintype.card E) * A.card = -(s : ℝ) * A.card / Fintype.card E := by
        ring
      rwa [e1, e2] at h
    have hstep3 := mul_le_mul_of_nonneg_right hanti hsum_mr_nonneg
    exact (hstep3.trans hstep2).trans hstep1
  · have hA_empty : T \ S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
    rw [hA_empty, Finset.sum_empty, mul_zero]
    exact hgain_nonneg

/-- Single-step expected marginal gain of `stochasticGreedyStep F s S` when
`s ≥ (|E| / k) * log(1 / ε)`: the expected increase is at least
`((1 - ε) / k) * ∑_{i ∈ T \ S} F(i | S)`. -/
theorem stochasticGreedyStep_gain_ge {E : Type*} [Fintype E] [DecidableEq E]
    {F : Finset E → ℝ} (hm : Monotone F) {k s : ℕ} (hk : 1 ≤ k) {ε : ℝ}
    (hε0 : 0 < ε) (hs : (Fintype.card E : ℝ) / k * Real.log (1 / ε) ≤ s) (S : Finset E)
    {T : Finset E} (hTk : T.card ≤ k) :
    (1 - ε) / k * (∑ i ∈ T \ S, marginalReturn F i S) ≤
      pmfExpect (stochasticGreedyStep F s S) F - F S := by
  by_cases hA : (T \ S).Nonempty
  · have hn_pos : (0 : ℝ) < Fintype.card E :=
      Nat.cast_pos.mpr (lt_of_lt_of_le hA.card_pos (Finset.card_le_univ _))
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hk)
    have hlog_le : Real.log (1 / ε) ≤ (s : ℝ) * k / Fintype.card E := by
      have hmul := mul_le_mul_of_nonneg_right hs (div_pos hk_pos hn_pos).le
      have hsimp : (Fintype.card E : ℝ) / k * Real.log (1 / ε) * (k / Fintype.card E) =
          Real.log (1 / ε) := by
        field_simp [hn_pos.ne', hk_pos.ne']
      rw [hsimp] at hmul
      simpa [mul_div_assoc] using hmul
    have hexp_le : Real.exp (-(s : ℝ) * k / Fintype.card E) ≤ ε := by
      have hneg : -(s : ℝ) * k / Fintype.card E ≤ Real.log ε := by
        rw [one_div, Real.log_inv] at hlog_le
        have harg : -(s : ℝ) * k / Fintype.card E = -((s : ℝ) * k / Fintype.card E) := by ring
        linarith
      calc Real.exp (-(s : ℝ) * k / Fintype.card E)
          ≤ Real.exp (Real.log ε) := Real.exp_le_exp.mpr hneg
        _ = ε := Real.exp_log hε0
    have hcoef : (1 - ε) / k ≤ (1 - Real.exp (-(s : ℝ) * k / Fintype.card E)) / k :=
      div_le_div_of_nonneg_right (by linarith) hk_pos.le
    have hmr_nonneg : 0 ≤ ∑ i ∈ T \ S, marginalReturn F i S :=
      Finset.sum_nonneg fun i _ ↦ hm.marginalReturn_nonneg i S
    exact (mul_le_mul_of_nonneg_right hcoef hmr_nonneg).trans
      (stochasticGreedyStep_gain_ge_exp hm s S hTk)
  · have hA_empty : T \ S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
    rw [hA_empty, Finset.sum_empty, mul_zero]
    rw [← pmfExpect_const (stochasticGreedyStep F s S) (F S), ← pmfExpect_sub]
    exact pmfExpect_nonneg fun S' hS' ↦
      sub_nonneg.mpr (hm (subset_of_mem_support_stochasticGreedyStep hS'))

/-! ### 3. Weakly Submodular Stochastic-Greedy Guarantees and Pruning Instantiations -/

private theorem one_sub_mul_one_sub_eps_div_nonneg {k : ℕ} (hk : 1 ≤ k) {ε γ : ℝ}
    (hε0 : 0 < ε) (_hε1 : ε < 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    0 ≤ 1 - γ * (1 - ε) / k := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hk)
  have hnum : γ * (1 - ε) ≤ (k : ℝ) := by
    have h1 : γ * (1 - ε) ≤ 1 := by nlinarith
    have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
    linarith
  exact sub_nonneg.mpr ((div_le_one hk_pos).mpr hnum)

private theorem stochasticGreedy_defect_le_pow {E : Type*} [Fintype E] [DecidableEq E]
    {F : Finset E → ℝ} (hm : Monotone F) {k s : ℕ} (hk : 1 ≤ k) {ε γ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (hs : (Fintype.card E : ℝ) / k * Real.log (1 / ε) ≤ s) {T : Finset E} (hTk : T.card ≤ k)
    (hγ0 : 0 ≤ γ)
    (hγ : ∀ t < k, ∀ S ∈ (stochasticGreedyPMF F s t).support, γ ≤ submodularityRatio F S k) :
    ∀ t ≤ k, F T - pmfExpect (stochasticGreedyPMF F s t) F ≤
      (1 - γ * (1 - ε) / k) ^ t * (F T - F ∅) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hk)
  have h0_mem : (∅ : Finset E) ∈ (stochasticGreedyPMF F s 0).support := by
    simp
  have hγ_le_one : γ ≤ 1 :=
    (hγ 0 (Nat.succ_le_iff.mp hk) ∅ h0_mem).trans (submodularityRatio_le_one F ∅ hk)
  have h1mα_nonneg : 0 ≤ 1 - γ * (1 - ε) / k :=
    one_sub_mul_one_sub_eps_div_nonneg hk hε0 hε1 hγ0 hγ_le_one
  intro t htk
  induction t with
  | zero =>
    have hbase : F T - pmfExpect (stochasticGreedyPMF F s 0) F = F T - F ∅ := by
      simp
    rw [hbase, pow_zero, one_mul]
  | succ m ih =>
    have hm_lt : m < k := Nat.lt_of_succ_le htk
    have hm_le : m ≤ k := Nat.le_of_lt hm_lt
    have hstep_support : ∀ S ∈ (stochasticGreedyPMF F s m).support,
        F T - pmfExpect (stochasticGreedyStep F s S) F ≤
          (1 - γ * (1 - ε) / k) * (F T - F S) := by
      intro S hS
      have hgain := stochasticGreedyStep_gain_ge hm hk hε0 hs S hTk
      have hsubmod := hm.submodularityRatio_mul_contractSetFn_le (U := S) subset_rfl
        ((Finset.card_le_card Finset.sdiff_subset).trans hTk) disjoint_sdiff_self_right
      have hcont_nonneg : 0 ≤ contractSetFn F S (T \ S) := by
        rw [contractSetFn_def]
        exact sub_nonneg.mpr (hm Finset.subset_union_right)
      have hγS : γ ≤ submodularityRatio F S k := hγ m hm_lt S hS
      have h1 : γ * contractSetFn F S (T \ S) ≤ ∑ i ∈ T \ S, marginalReturn F i S :=
        (mul_le_mul_of_nonneg_right hγS hcont_nonneg).trans hsubmod
      have hFT_le : F T - F S ≤ contractSetFn F S (T \ S) := by
        rw [contractSetFn_def, Finset.sdiff_union_self_eq_union]
        exact sub_le_sub_right (hm Finset.subset_union_left) (F S)
      have h2 : γ * (F T - F S) ≤ ∑ i ∈ T \ S, marginalReturn F i S :=
        (mul_le_mul_of_nonneg_left hFT_le hγ0).trans h1
      have h1mε_pos : 0 ≤ (1 - ε) / k := div_nonneg (by linarith) hk_pos.le
      have h3 : γ * (1 - ε) / k * (F T - F S) ≤
          pmfExpect (stochasticGreedyStep F s S) F - F S := by
        have hmul := mul_le_mul_of_nonneg_left h2 h1mε_pos
        have heq : (1 - ε) / k * (γ * (F T - F S)) = γ * (1 - ε) / k * (F T - F S) := by ring
        rw [heq] at hmul
        exact hmul.trans hgain
      linarith
    have hbind_step : F T - pmfExpect (stochasticGreedyPMF F s (m + 1)) F ≤
        (1 - γ * (1 - ε) / k) * (F T - pmfExpect (stochasticGreedyPMF F s m) F) := by
      let pm : PMF (Finset E) := stochasticGreedyPMF F s m
      have h_lhs : F T - pmfExpect (stochasticGreedyPMF F s (m + 1)) F =
          pmfExpect pm (fun S ↦ F T - pmfExpect (stochasticGreedyStep F s S) F) := by
        change F T - pmfExpect (pm.bind (stochasticGreedyStep F s)) F = _
        rw [pmfExpect_bind, pmfExpect_sub, pmfExpect_const]
      have h_rhs : (1 - γ * (1 - ε) / k) * (F T - pmfExpect pm F) =
          pmfExpect pm (fun S ↦ (1 - γ * (1 - ε) / k) * (F T - F S)) := by
        rw [pmfExpect_const_mul, pmfExpect_sub, pmfExpect_const]
      rw [h_lhs, h_rhs]
      exact pmfExpect_mono hstep_support
    calc F T - pmfExpect (stochasticGreedyPMF F s (m + 1)) F
        ≤ (1 - γ * (1 - ε) / k) * (F T - pmfExpect (stochasticGreedyPMF F s m) F) := hbind_step
      _ ≤ (1 - γ * (1 - ε) / k) * ((1 - γ * (1 - ε) / k) ^ m * (F T - F ∅)) :=
          mul_le_mul_of_nonneg_left (ih hm_le) h1mα_nonneg
      _ = (1 - γ * (1 - ε) / k) ^ (m + 1) * (F T - F ∅) := by rw [pow_succ']; ring

/-- Polynomial expected approximation guarantee for `Stochastic-Greedy` on non-negative monotone
weakly submodular functions: if `γ ≤ submodularityRatio F S k` for every subset `S` of size `< k`
and `s ≥ (|E| / k) * log(1 / ε)`, then
`(1 - (1 - γ (1 - ε) / k) ^ k) * F(T) ≤ E[F(S_k)]` for every `T` with `|T| ≤ k`. -/
theorem stochasticGreedy_approx_pow {E : Type*} [Fintype E] [DecidableEq E]
    {F : Finset E → ℝ} (h0 : 0 ≤ F ∅) (hm : Monotone F) {k s : ℕ} (hk : 1 ≤ k) {ε γ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (hs : (Fintype.card E : ℝ) / k * Real.log (1 / ε) ≤ s) {T : Finset E} (hTk : T.card ≤ k)
    (hγ0 : 0 ≤ γ) (hγ : ∀ S : Finset E, S.card < k → γ ≤ submodularityRatio F S k) :
    (1 - (1 - γ * (1 - ε) / k) ^ k) * F T ≤ pmfExpect (stochasticGreedyPMF F s k) F := by
  have hdef := stochasticGreedy_defect_le_pow hm hk hε0 hε1 hs hTk hγ0
    (fun t htk S hS ↦ hγ S ((card_le_of_mem_support_stochasticGreedyPMF hS).trans_lt htk))
    k le_rfl
  have hγ1 : γ ≤ 1 := (hγ ∅ hk).trans (submodularityRatio_le_one F ∅ hk)
  have hpow_nonneg : 0 ≤ (1 - γ * (1 - ε) / k) ^ k :=
    pow_nonneg (one_sub_mul_one_sub_eps_div_nonneg hk hε0 hε1 hγ0 hγ1) k
  linarith [mul_nonneg hpow_nonneg h0]

/-- Multiplicative-exponential expected approximation guarantee for `Stochastic-Greedy`: under the
same weak-submodularity and sample-size hypotheses,
`(1 - exp(- γ (1 - ε))) * F(T) ≤ E[F(S_k)]`. -/
theorem stochasticGreedy_approx_exp_mul {E : Type*} [Fintype E] [DecidableEq E]
    {F : Finset E → ℝ} (h0 : 0 ≤ F ∅) (hm : Monotone F) {k s : ℕ} (hk : 1 ≤ k) {ε γ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (hs : (Fintype.card E : ℝ) / k * Real.log (1 / ε) ≤ s) {T : Finset E} (hTk : T.card ≤ k)
    (hγ0 : 0 ≤ γ) (hγ : ∀ S : Finset E, S.card < k → γ ≤ submodularityRatio F S k) :
    (1 - Real.exp (-γ * (1 - ε))) * F T ≤ pmfExpect (stochasticGreedyPMF F s k) F := by
  have hpow := stochasticGreedy_approx_pow h0 hm hk hε0 hε1 hs hTk hγ0 hγ
  have hFT_nonneg : 0 ≤ F T := h0.trans (hm (Finset.empty_subset T))
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hk)
  have hγ1 : γ ≤ 1 := (hγ ∅ hk).trans (submodularityRatio_le_one F ∅ hk)
  have hbase_nonneg : 0 ≤ 1 - γ * (1 - ε) / k :=
    one_sub_mul_one_sub_eps_div_nonneg hk hε0 hε1 hγ0 hγ1
  have hexp_step : 1 - γ * (1 - ε) / k ≤ Real.exp (-(γ * (1 - ε) / k)) :=
    Real.one_sub_le_exp_neg (γ * (1 - ε) / k)
  have hpow_le : (1 - γ * (1 - ε) / k) ^ k ≤ Real.exp (-γ * (1 - ε)) := by
    calc (1 - γ * (1 - ε) / k) ^ k
        ≤ (Real.exp (-(γ * (1 - ε) / k))) ^ k := pow_le_pow_left₀ hbase_nonneg hexp_step k
      _ = Real.exp ((k : ℝ) * (-(γ * (1 - ε) / k))) := (Real.exp_nat_mul _ k).symm
      _ = Real.exp (-γ * (1 - ε)) := by
          congr 1
          field_simp [hk_pos.ne']
  exact (mul_le_mul_of_nonneg_right (by linarith) hFT_nonneg).trans hpow

/-- Additive-`ε` expected approximation guarantee for `Stochastic-Greedy` on non-negative monotone
weakly submodular functions: `(1 - exp(-γ) - ε) * F(T) ≤ E[F(S_k)]` for every `T` with
`|T| ≤ k`. -/
theorem stochasticGreedy_approx {E : Type*} [Fintype E] [DecidableEq E]
    {F : Finset E → ℝ} (h0 : 0 ≤ F ∅) (hm : Monotone F) {k s : ℕ} (hk : 1 ≤ k) {ε γ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (hs : (Fintype.card E : ℝ) / k * Real.log (1 / ε) ≤ s) {T : Finset E} (hTk : T.card ≤ k)
    (hγ0 : 0 ≤ γ) (hγ : ∀ S : Finset E, S.card < k → γ ≤ submodularityRatio F S k) :
    (1 - Real.exp (-γ) - ε) * F T ≤ pmfExpect (stochasticGreedyPMF F s k) F := by
  have hexp := stochasticGreedy_approx_exp_mul h0 hm hk hε0 hε1 hs hTk hγ0 hγ
  have hFT_nonneg : 0 ≤ F T := h0.trans (hm (Finset.empty_subset T))
  have hle := one_sub_exp_sub_eps_le (γ := γ) hε0.le hε1.le
  exact (mul_le_mul_of_nonneg_right hle hFT_nonneg).trans hexp

/-- Support-localized `Stochastic-Greedy` guarantee: it suffices that
`γ ≤ submodularityRatio F S k` hold on subsets `S` in the support of the terminal distribution
`stochasticGreedyPMF F s k`. -/
theorem stochasticGreedy_approx_of_support {E : Type*} [Fintype E] [DecidableEq E]
    {F : Finset E → ℝ} (h0 : 0 ≤ F ∅) (hm : Monotone F) {k s : ℕ} (hk : 1 ≤ k) {ε γ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (hs : (Fintype.card E : ℝ) / k * Real.log (1 / ε) ≤ s) {T : Finset E} (hTk : T.card ≤ k)
    (hγ0 : 0 ≤ γ)
    (hγ : ∀ S ∈ (stochasticGreedyPMF F s k).support, γ ≤ submodularityRatio F S k) :
    (1 - Real.exp (-γ) - ε) * F T ≤ pmfExpect (stochasticGreedyPMF F s k) F := by
  have hdef := stochasticGreedy_defect_le_pow hm hk hε0 hε1 hs hTk hγ0
    (fun t htk S hS ↦ by
      obtain ⟨S', hS', hSS'⟩ := exists_superset_mem_support_stochasticGreedyPMF htk.le hS
      exact (hγ S' hS').trans (submodularityRatio_anti_set F hk hSS'))
    k le_rfl
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hk)
  rcases (stochasticGreedyPMF F s k).support_nonempty with ⟨S₀, hS₀⟩
  have hγ1 : γ ≤ 1 := (hγ S₀ hS₀).trans (submodularityRatio_le_one F S₀ hk)
  have hbase_nonneg : 0 ≤ 1 - γ * (1 - ε) / k :=
    one_sub_mul_one_sub_eps_div_nonneg hk hε0 hε1 hγ0 hγ1
  have hpow_nonneg : 0 ≤ (1 - γ * (1 - ε) / k) ^ k := pow_nonneg hbase_nonneg k
  have hpow : (1 - (1 - γ * (1 - ε) / k) ^ k) * F T ≤
      pmfExpect (stochasticGreedyPMF F s k) F := by
    linarith [mul_nonneg hpow_nonneg h0]
  have hFT_nonneg : 0 ≤ F T := h0.trans (hm (Finset.empty_subset T))
  have hpow_le : (1 - γ * (1 - ε) / k) ^ k ≤ Real.exp (-γ * (1 - ε)) := by
    calc (1 - γ * (1 - ε) / k) ^ k
        ≤ (Real.exp (-(γ * (1 - ε) / k))) ^ k :=
          pow_le_pow_left₀ hbase_nonneg (Real.one_sub_le_exp_neg _) k
      _ = Real.exp ((k : ℝ) * (-(γ * (1 - ε) / k))) := (Real.exp_nat_mul _ k).symm
      _ = Real.exp (-γ * (1 - ε)) := by
          congr 1
          field_simp [hk_pos.ne']
  have hle := one_sub_exp_sub_eps_le (γ := γ) hε0.le hε1.le
  have hcoef : 1 - Real.exp (-γ) - ε ≤ 1 - (1 - γ * (1 - ε) / k) ^ k := by linarith
  exact (mul_le_mul_of_nonneg_right hcoef hFT_nonneg).trans hpow

private theorem single_vec_proj_gain_bound {N V : Type*} [Fintype N] [Fintype V] [DecidableEq V]
    [Nonempty V] (B : Matrix N V ℝ) {k : ℕ} (hk : 1 ≤ k) {L S : Finset V}
    (hLS_card : (S ∪ L).card ≤ 2 * k)
    {ν : ℝ} (hν_pos : 0 < ν) (hν_ge : sparseMaxEigSq B (k + 1) ≤ ν)
    (y : EuclideanSpace ℝ N) :
    sparseMinEigSq B (2 * k) * (‖colSpanProj B (S ∪ L) y‖ ^ 2 - ‖colSpanProj B L y‖ ^ 2) ≤
      ν * ∑ i ∈ S, (‖colSpanProj B (insert i L) y‖ ^ 2 - ‖colSpanProj B L y‖ ^ 2) := by
  let xL := sparseLS B L y
  let xSL := sparseLS B (S ∪ L) y
  let d := xSL - xL
  let rL := colSpanRes B L y
  let rSL := colSpanRes B (S ∪ L) y
  have hd_supp : vecSupp d ⊆ S ∪ L := by
    rw [vecSupp_subset_iff]
    intro j hj
    have hjS : j ∉ S := fun hs ↦ hj (Finset.mem_union_left L hs)
    have hjL : j ∉ L := fun hl ↦ hj (Finset.mem_union_right S hl)
    simp [d, xSL, xL, sparseLS_apply_of_notMem B y hj, sparseLS_apply_of_notMem B y hjL]
  have hd_l0 : d.l0Norm ≤ 2 * k := by
    rw [← card_vecSupp_eq_l0Norm]
    exact (Finset.card_le_card hd_supp).trans hLS_card
  have hmin_eig : sparseMinEigSq B (2 * k) * ‖d‖ ^ 2 ≤ ‖matVecLin B d‖ ^ 2 :=
    sparseMinEigSq_mul_norm_sq_le B hd_l0
  have hBd : matVecLin B d = colSpanProj B (S ∪ L) y - colSpanProj B L y := by
    simp [d, xSL, xL]
  have hBd_mem : matVecLin B d ∈ colSubspace B (S ∪ L) := by
    rw [hBd]
    exact (colSubspace B (S ∪ L)).sub_mem (colSpanProj_mem B (S ∪ L) y)
      (colSubspace_mono B Finset.subset_union_right (colSpanProj_mem B L y))
  have horth : ⟪rSL, matVecLin B d⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact inner_colSpanRes_eq_zero_of_mem hBd_mem y
  have hrL_decomp : rL = rSL + matVecLin B d := by
    simp [rL, rSL, hBd, colSpanRes_def]
  have hproj_diff : ‖colSpanProj B (S ∪ L) y‖ ^ 2 - ‖colSpanProj B L y‖ ^ 2 =
      ‖matVecLin B d‖ ^ 2 := by
    have hpyth_L := norm_sq_eq_colSpanProj_add_colSpanRes B L y
    have hpyth_SL := norm_sq_eq_colSpanProj_add_colSpanRes B (S ∪ L) y
    have hrL_sq : ‖rL‖ ^ 2 = ‖rSL‖ ^ 2 + ‖matVecLin B d‖ ^ 2 := by
      rw [hrL_decomp, norm_add_sq_real, horth, mul_zero, add_zero]
    linarith
  have hinner_eq : ‖matVecLin B d‖ ^ 2 = ∑ i ∈ S, d i * ⟪colVec B i, rL⟫_ℝ := by
    have h1 : ‖matVecLin B d‖ ^ 2 = ⟪matVecLin B d, rL⟫_ℝ := by
      have horth' : ⟪matVecLin B d, rSL⟫_ℝ = 0 := (real_inner_comm _ _).trans horth
      rw [hrL_decomp, inner_add_right, horth', zero_add, real_inner_self_eq_norm_sq]
    rw [h1, matVecLin_apply_eq_sum B d, sum_inner]
    simp_rw [real_inner_smul_left]
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    intro j _ hjS
    by_cases hjL : j ∈ L
    · rw [inner_colVec_colSpanRes_eq_zero B hjL y, mul_zero]
    · have hjSL : j ∉ S ∪ L := by simp [hjS, hjL]
      rw [vecSupp_subset_iff.mp hd_supp j hjSL, zero_mul]
  have hcs : (∑ i ∈ S, d i * ⟪colVec B i, rL⟫_ℝ) ^ 2 ≤
      (∑ i ∈ S, (d i) ^ 2) * (∑ i ∈ S, ⟪colVec B i, rL⟫_ℝ ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq S (fun i ↦ d i) (fun i ↦ ⟪colVec B i, rL⟫_ℝ)
  have hd_sum_le : ∑ i ∈ S, (d i) ^ 2 ≤ ‖d‖ ^ 2 := by
    have hnorm_d : ‖d‖ ^ 2 = ∑ j : V, (d j) ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      simp [Real.norm_eq_abs, sq_abs]
    rw [hnorm_d]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  have hupper : sparseMinEigSq B (2 * k) * ‖matVecLin B d‖ ^ 2 ≤
      ∑ i ∈ S, ⟪colVec B i, rL⟫_ℝ ^ 2 := by
    by_cases hBd0 : ‖matVecLin B d‖ ^ 2 = 0
    · rw [hBd0, mul_zero]
      exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    · have hBd_pos : 0 < ‖matVecLin B d‖ ^ 2 :=
        lt_of_le_of_ne (sq_nonneg _) (Ne.symm hBd0)
      have hsq_chain : sparseMinEigSq B (2 * k) * (‖matVecLin B d‖ ^ 2) ^ 2 ≤
          ‖matVecLin B d‖ ^ 2 * (∑ i ∈ S, ⟪colVec B i, rL⟫_ℝ ^ 2) := by
        have hsum_g_nonneg : 0 ≤ ∑ i ∈ S, ⟪colVec B i, rL⟫_ℝ ^ 2 :=
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        have hμ_nonneg : 0 ≤ sparseMinEigSq B (2 * k) := sparseMinEigSq_nonneg B (2 * k)
        calc sparseMinEigSq B (2 * k) * (‖matVecLin B d‖ ^ 2) ^ 2
            = sparseMinEigSq B (2 * k) * (∑ i ∈ S, d i * ⟪colVec B i, rL⟫_ℝ) ^ 2 := by
              rw [hinner_eq]
          _ ≤ sparseMinEigSq B (2 * k) *
                ((∑ i ∈ S, (d i) ^ 2) * (∑ i ∈ S, ⟪colVec B i, rL⟫_ℝ ^ 2)) :=
              mul_le_mul_of_nonneg_left hcs hμ_nonneg
          _ ≤ sparseMinEigSq B (2 * k) * (‖d‖ ^ 2 * (∑ i ∈ S, ⟪colVec B i, rL⟫_ℝ ^ 2)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hd_sum_le hsum_g_nonneg) hμ_nonneg
          _ = (sparseMinEigSq B (2 * k) * ‖d‖ ^ 2) * (∑ i ∈ S, ⟪colVec B i, rL⟫_ℝ ^ 2) := by
              ring
          _ ≤ ‖matVecLin B d‖ ^ 2 * (∑ i ∈ S, ⟪colVec B i, rL⟫_ℝ ^ 2) :=
              mul_le_mul_of_nonneg_right hmin_eig hsum_g_nonneg
      nlinarith
  have hlower_each : ∀ i ∈ S,
      ⟪colVec B i, rL⟫_ℝ ^ 2 ≤
        ν * (‖colSpanProj B (insert i L) y‖ ^ 2 - ‖colSpanProj B L y‖ ^ 2) := by
    intro i _
    let t := ⟪colVec B i, rL⟫_ℝ / ν
    let z := xL + t • EuclideanSpace.single i (1 : ℝ)
    have hz_supp : ∀ j ∉ insert i L, z j = 0 := by
      intro j hj
      have hji : j ≠ i := fun h ↦ hj (h ▸ Finset.mem_insert_self i L)
      have hjL : j ∉ L := fun h ↦ hj (Finset.mem_insert_of_mem h)
      simp [z, xL, sparseLS_apply_of_notMem B y hjL, hji]
    have hmin_ins := (isSparseLSMinimizer_iff.mp
      (sparseLS_isSparseLSMinimizer B (insert i L) y)).2 z hz_supp
    rw [matVecLin_sparseLS, ← colSpanRes_def] at hmin_ins
    have hyBz : y - matVecLin B z = rL - t • colVec B i := by
      dsimp only [z]
      rw [map_add, map_smul, matVecLin_single, one_smul]
      simp [xL, rL, colSpanRes_def, sub_sub]
    rw [hyBz, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_comm (colVec B i) rL] at hmin_ins
    have hcol_le : ‖colVec B i‖ ^ 2 ≤ ν := by
      have hl0 : (EuclideanSpace.single i (1 : ℝ)).l0Norm ≤ k + 1 := by
        rw [EuclideanSpace.l0Norm_single_of_ne_zero i one_ne_zero]
        omega
      have hmax := norm_sq_le_sparseMaxEigSq_mul_norm_sq B (by omega : 1 ≤ k + 1) hl0
      rw [matVecLin_single, one_smul] at hmax
      have hn1 : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by simp
      rw [hn1, one_pow, mul_one] at hmax
      exact hmax.trans hν_ge
    have hpyth_L := norm_sq_eq_colSpanProj_add_colSpanRes B L y
    have hpyth_iL := norm_sq_eq_colSpanProj_add_colSpanRes B (insert i L) y
    have ht_quad : ⟪colVec B i, rL⟫_ℝ ^ 2 / ν ≤
        2 * (t * ⟪colVec B i, rL⟫_ℝ) - t ^ 2 * ‖colVec B i‖ ^ 2 := by
      have ht_mul : t ^ 2 * ‖colVec B i‖ ^ 2 ≤ t ^ 2 * ν :=
        mul_le_mul_of_nonneg_left hcol_le (sq_nonneg t)
      have hid : 2 * (t * ⟪colVec B i, rL⟫_ℝ) - t ^ 2 * ν = ⟪colVec B i, rL⟫_ℝ ^ 2 / ν := by
        dsimp [t]
        field_simp [hν_pos.ne']
        ring
      linarith
    have hres_diff : ⟪colVec B i, rL⟫_ℝ ^ 2 / ν ≤
        ‖colSpanProj B (insert i L) y‖ ^ 2 - ‖colSpanProj B L y‖ ^ 2 := by
      linarith
    have hmul := (div_le_iff₀ hν_pos).mp hres_diff
    linarith
  rw [hproj_diff]
  calc sparseMinEigSq B (2 * k) * ‖matVecLin B d‖ ^ 2
      ≤ ∑ i ∈ S, ⟪colVec B i, rL⟫_ℝ ^ 2 := hupper
    _ ≤ ∑ i ∈ S, ν * (‖colSpanProj B (insert i L) y‖ ^ 2 - ‖colSpanProj B L y‖ ^ 2) :=
        Finset.sum_le_sum hlower_each
    _ = ν * ∑ i ∈ S, (‖colSpanProj B (insert i L) y‖ ^ 2 - ‖colSpanProj B L y‖ ^ 2) := by
        rw [← Finset.mul_sum]

private theorem submodularityRatio_asymPruningObj_ge_aux {N V M : Type*} [Fintype N] [Fintype V]
    [DecidableEq V] [Nonempty V] [Fintype M] (A B : Matrix N V ℝ) (W : Matrix V M ℝ)
    {k : ℕ} (hk : 1 ≤ k) {U : Finset V} (hUk : U.card ≤ k) :
    sparseMinEigSq B (2 * k) / sparseMaxEigSq B (k + 1) ≤
      submodularityRatio (asymPruningObj A B W) U k := by
  let ν := sparseMaxEigSq B (k + 1)
  have hν_nonneg : 0 ≤ ν := sparseMaxEigSq_nonneg B (by omega : 1 ≤ k + 1)
  rcases eq_or_lt_of_le hν_nonneg with hν0 | hν_pos
  · change sparseMinEigSq B (2 * k) / ν ≤ _
    rw [← hν0, div_zero]
    exact (monotone_asymPruningObj A B W).submodularityRatio_nonneg U k
  · have hc1 : sparseMinEigSq B (2 * k) / ν ≤ 1 := by
      refine (div_le_one hν_pos).mpr ?_
      exact (sparseMinEigSq_anti B (by omega : 1 ≤ k + 1) (by omega : k + 1 ≤ 2 * k)).trans
        (sparseMinEigSq_le_sparseMaxEigSq B (by omega : 1 ≤ k + 1))
    refine le_submodularityRatio_of_le_one hc1 fun L S hLU hSk hLS hne0 ↦ ?_
    have hpos : 0 < contractSetFn (asymPruningObj A B W) L S := by
      refine lt_of_le_of_ne ?_ (Ne.symm hne0)
      rw [contractSetFn_def]
      exact sub_nonneg.mpr (monotone_asymPruningObj A B W Finset.subset_union_right)
    rw [div_le_div_iff₀ hν_pos hpos]
    have hLS_card : (S ∪ L).card ≤ 2 * k := by
      have h1 := Finset.card_union_le S L
      have h2 := Finset.card_le_card hLU
      omega
    have h_lhs : contractSetFn (asymPruningObj A B W) L S =
        ∑ m : M, (‖colSpanProj B (S ∪ L) (colVec (A * W) m)‖ ^ 2 -
          ‖colSpanProj B L (colVec (A * W) m)‖ ^ 2) := by
      rw [contractSetFn_def, asymPruningObj_eq_sum_proj_sq, asymPruningObj_eq_sum_proj_sq,
        ← Finset.sum_sub_distrib]
    have h_rhs : ∑ i ∈ S, marginalReturn (asymPruningObj A B W) i L =
        ∑ m : M, ∑ i ∈ S, (‖colSpanProj B (insert i L) (colVec (A * W) m)‖ ^ 2 -
          ‖colSpanProj B L (colVec (A * W) m)‖ ^ 2) := by
      simp_rw [marginalReturn_def, asymPruningObj_eq_sum_proj_sq, ← Finset.sum_sub_distrib]
      rw [Finset.sum_comm]
    rw [h_lhs, h_rhs, Finset.mul_sum, mul_comm (_ : ℝ) ν, Finset.mul_sum]
    exact Finset.sum_le_sum fun m _ ↦
      single_vec_proj_gain_bound B hk hLS_card hν_pos le_rfl (colVec (A * W) m)

/-- Multiplicative-exponential `Stochastic-Greedy` guarantee instantiated on the asymmetric
reweighted input-change objective `asymPruningObj A B W` with sparse singular-value ratio
`γ = sparseMinEigSq B (2 * k) / sparseMaxEigSq B (k + 1)`. -/
theorem stochasticGreedy_asymPruningObj_approx_exp_mul {N V M : Type*} [Fintype N] [Fintype V]
    [DecidableEq V] [Nonempty V] [Fintype M] (A B : Matrix N V ℝ) (W : Matrix V M ℝ)
    {k s : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hs : (Fintype.card V : ℝ) / k * Real.log (1 / ε) ≤ s) {T : Finset V} (hTk : T.card ≤ k) :
    let γ := sparseMinEigSq B (2 * k) / sparseMaxEigSq B (k + 1)
    (1 - Real.exp (-γ * (1 - ε))) * asymPruningObj A B W T ≤
      pmfExpect (stochasticGreedyPMF (asymPruningObj A B W) s k) (asymPruningObj A B W) := by
  intro γ
  have hγ0 : 0 ≤ γ :=
    div_nonneg (sparseMinEigSq_nonneg B (2 * k)) (sparseMaxEigSq_nonneg B (by omega : 1 ≤ k + 1))
  exact stochasticGreedy_approx_exp_mul (asymPruningObj_empty A B W).ge
    (monotone_asymPruningObj A B W) hk hε0 hε1 hs hTk hγ0
    (fun S hSk ↦ submodularityRatio_asymPruningObj_ge_aux A B W hk hSk.le)

/-- Additive-`ε` `Stochastic-Greedy` guarantee instantiated on the asymmetric reweighted
input-change objective `asymPruningObj A B W` with sparse singular-value ratio
`γ = sparseMinEigSq B (2 * k) / sparseMaxEigSq B (k + 1)`. -/
theorem stochasticGreedy_asymPruningObj_approx {N V M : Type*} [Fintype N] [Fintype V]
    [DecidableEq V] [Nonempty V] [Fintype M] (A B : Matrix N V ℝ) (W : Matrix V M ℝ)
    {k s : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hs : (Fintype.card V : ℝ) / k * Real.log (1 / ε) ≤ s) {T : Finset V} (hTk : T.card ≤ k) :
    let γ := sparseMinEigSq B (2 * k) / sparseMaxEigSq B (k + 1)
    (1 - Real.exp (-γ) - ε) * asymPruningObj A B W T ≤
      pmfExpect (stochasticGreedyPMF (asymPruningObj A B W) s k) (asymPruningObj A B W) := by
  intro γ
  have hγ0 : 0 ≤ γ :=
    div_nonneg (sparseMinEigSq_nonneg B (2 * k)) (sparseMaxEigSq_nonneg B (by omega : 1 ≤ k + 1))
  exact stochasticGreedy_approx (asymPruningObj_empty A B W).ge (monotone_asymPruningObj A B W) hk
    hε0 hε1 hs hTk hγ0
    (fun S hSk ↦ submodularityRatio_asymPruningObj_ge_aux A B W hk hSk.le)

/-- Multiplicative-exponential `Stochastic-Greedy` guarantee instantiated on the symmetric
single-layer pruning objective `pruningObj A W` with sparse singular-value ratio
`γ = sparseMinEigSq A (2 * k) / sparseMaxEigSq A (k + 1)`. -/
theorem stochasticGreedy_pruningObj_approx_exp_mul {N V M : Type*} [Fintype N] [Fintype V]
    [DecidableEq V] [Nonempty V] [Fintype M] (A : Matrix N V ℝ) (W : Matrix V M ℝ)
    {k s : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hs : (Fintype.card V : ℝ) / k * Real.log (1 / ε) ≤ s) {T : Finset V} (hTk : T.card ≤ k) :
    let γ := sparseMinEigSq A (2 * k) / sparseMaxEigSq A (k + 1)
    (1 - Real.exp (-γ * (1 - ε))) * pruningObj A W T ≤
      pmfExpect (stochasticGreedyPMF (pruningObj A W) s k) (pruningObj A W) := by
  have heq : pruningObj A W = asymPruningObj A A W := funext (pruningObj_def A W)
  rw [heq]
  exact stochasticGreedy_asymPruningObj_approx_exp_mul A A W hk hε0 hε1 hs hTk

/-- Additive-`ε` `Stochastic-Greedy` guarantee instantiated on the symmetric single-layer pruning
objective `pruningObj A W` with sparse singular-value ratio
`γ = sparseMinEigSq A (2 * k) / sparseMaxEigSq A (k + 1)`. -/
theorem stochasticGreedy_pruningObj_approx {N V M : Type*} [Fintype N] [Fintype V]
    [DecidableEq V] [Nonempty V] [Fintype M] (A : Matrix N V ℝ) (W : Matrix V M ℝ)
    {k s : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hs : (Fintype.card V : ℝ) / k * Real.log (1 / ε) ≤ s) {T : Finset V} (hTk : T.card ≤ k) :
    let γ := sparseMinEigSq A (2 * k) / sparseMaxEigSq A (k + 1)
    (1 - Real.exp (-γ) - ε) * pruningObj A W T ≤
      pmfExpect (stochasticGreedyPMF (pruningObj A W) s k) (pruningObj A W) := by
  have heq : pruningObj A W = asymPruningObj A A W := funext (pruningObj_def A W)
  rw [heq]
  exact stochasticGreedy_asymPruningObj_approx A A W hk hε0 hε1 hs hTk

/-! ### 4. Counterexample to the Unadjusted `(1 - e^{-\gamma})` Expectation Bound -/

private theorem exp_neg_one_bounds :
    Real.exp (-1) < 1 / 2 ∧ 0 < 1 - Real.exp (-1) - Real.exp (-(1 / 2 : ℝ)) := by
  have he1_ge : (8 : ℝ) / 3 ≤ Real.exp 1 := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 4
    have hsum : ∑ i ∈ Finset.range 4, (1 : ℝ) ^ i / (i.factorial : ℝ) = 8 / 3 := by
      simp [Finset.sum_range_succ, Nat.factorial]
      norm_num
    linarith
  have he_half_ge : (13 : ℝ) / 8 ≤ Real.exp (1 / 2 : ℝ) := by
    have h := Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
    linarith
  have he_neg1_le : Real.exp (-1) ≤ 3 / 8 := by
    rw [Real.exp_neg]
    have hpos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
    rw [inv_le_iff_one_le_mul₀ hpos]
    linarith
  have he_neg_half_le : Real.exp (-(1 / 2 : ℝ)) ≤ 8 / 13 := by
    rw [Real.exp_neg]
    have hpos : (0 : ℝ) < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
    rw [inv_le_iff_one_le_mul₀ hpos]
    linarith
  constructor <;> linarith

private theorem counterexample_pruningObj_eval (S : Finset (Fin 2)) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let W : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    pruningObj A W S = if (0 : Fin 2) ∈ S then 1 else 0 := by
  intro A W
  have hW_norm : ‖colVec W 0‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    simp [W, Real.norm_eq_abs, sq_abs]
  have hAW : A * W = W := Matrix.one_mul W
  have hF0 : pruningObj A W {0} = 1 := by
    rw [pruningObj_eq_sum_proj_sq, Fin.sum_univ_one, hAW]
    have hcol_eq : colVec W 0 = colVec A 0 := by
      ext i
      fin_cases i <;> simp [A, W]
    have hmem : colVec W 0 ∈ colSubspace A {0} := by
      rw [hcol_eq]
      exact colVec_mem_colSubspace A (Finset.mem_singleton_self (0 : Fin 2))
    rw [colSpanProj_eq_self_of_mem hmem, hW_norm]
  have hF1 : pruningObj A W {1} = 0 := by
    rw [pruningObj_eq_sum_proj_sq, Fin.sum_univ_one, hAW]
    let p := colSpanProj A {1} (colVec W 0)
    have hp_mem : p ∈ colSubspace A {1} := colSpanProj_mem A {1} (colVec W 0)
    rcases mem_colSubspace_iff.mp hp_mem with ⟨x, hx, hAx⟩
    have hx0 : x 0 = 0 := hx 0 (by decide)
    have hp0 : p 0 = 0 := by
      rw [← hAx, matVecLin_apply_apply, Fin.sum_univ_two]
      simp [A, hx0]
    have horth_W : ⟪p, colVec W 0⟫_ℝ = 0 := by
      simp [PiLp.inner_apply, W, hp0]
    have horth_res : ⟪p, colSpanRes A {1} (colVec W 0)⟫_ℝ = 0 :=
      inner_colSpanRes_eq_zero_of_mem hp_mem (colVec W 0)
    rw [colSpanRes_def, inner_sub_right, horth_W, zero_sub, neg_eq_zero,
      real_inner_self_eq_norm_sq] at horth_res
    exact horth_res
  have hFuniv : pruningObj A W Finset.univ = 1 := by
    rw [pruningObj_univ, hAW, frobenius_norm_sq_eq_sum_colVec, Fin.sum_univ_one, hW_norm]
  by_cases h0S : (0 : Fin 2) ∈ S
  · simp only [h0S, ↓reduceIte]
    apply le_antisymm
    · rw [← hFuniv]
      exact monotone_pruningObj A W (Finset.subset_univ S)
    · rw [← hF0]
      exact monotone_pruningObj A W (Finset.singleton_subset_iff.mpr h0S)
  · simp only [h0S, ↓reduceIte]
    have hsub1 : S ⊆ ({1} : Finset (Fin 2)) := by
      intro j hj
      fin_cases j
      · exact False.elim (h0S hj)
      · exact Finset.mem_singleton_self 1
    apply le_antisymm
    · rw [← hF1]
      exact monotone_pruningObj A W hsub1
    · exact pruningObj_nonneg A W S

/-- Concrete full-rank instance on `V = Fin 2`, `N = Fin 2`, `M = Fin 1` (`A = 1`, `k = 1`,
`s = 1`, `ε = exp(-1/2)`) where `s = (|V| / k) * log(1 / ε)`, `submodularityRatio F U 1 = 1` for
all `U`, and `0 < 1 - exp(-1) - ε`, yet `E[F(S_1)] = 1 / 2 < (1 - exp(-1)) * F({0})`, showing that
the `- ε` term in the `Stochastic-Greedy` guarantee cannot be omitted. -/
theorem counterexample_stochasticGreedy_missing_eps :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let W : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    let F : Finset (Fin 2) → ℝ := pruningObj A W
    let ε : ℝ := Real.exp (-(1 / 2 : ℝ))
    (0 < ε ∧ ε < 1) ∧
      (1 : ℝ) = (Fintype.card (Fin 2) : ℝ) / (1 : ℕ) * Real.log (1 / ε) ∧
      (∀ U : Finset (Fin 2), submodularityRatio F U 1 = 1) ∧
      (∀ S : Finset (Fin 2), F S ≤ F {0}) ∧
      0 < 1 - Real.exp (-1) - ε ∧
      pmfExpect (stochasticGreedyPMF F 1 1) F = 1 / 2 ∧
      pmfExpect (stochasticGreedyPMF F 1 1) F < (1 - Real.exp (-1)) * F {0} := by
  intro A W F ε
  have hFeval : ∀ S : Finset (Fin 2), F S = if (0 : Fin 2) ∈ S then 1 else 0 :=
    counterexample_pruningObj_eval
  have hFsum :
      F = fun S : Finset (Fin 2) ↦ ∑ i ∈ S, (if i = (0 : Fin 2) then (1 : ℝ) else 0) := by
    ext S
    rw [hFeval S]
    by_cases h0S : (0 : Fin 2) ∈ S <;> simp [h0S]
  have hε0 : 0 < ε := Real.exp_pos _
  have hε1 : ε < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hs_eq : (1 : ℝ) = (Fintype.card (Fin 2) : ℝ) / (1 : ℕ) * Real.log (1 / ε) := by
    have hlog : Real.log (1 / ε) = 1 / 2 := by
      dsimp [ε]
      rw [one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
    rw [hlog]
    norm_num
  have hsubmod : TauCeti.IsSubmodular F := by
    rw [hFsum]
    exact (isPolymatroidFn_finsetSum (fun i : Fin 2 ↦ by by_cases h : i = 0 <;> simp [h])).2.2
  have hratio : ∀ U : Finset (Fin 2), submodularityRatio F U 1 = 1 := fun U ↦
    (monotone_pruningObj A W).submodularityRatio_eq_one_of_isSubmodular hsubmod U le_rfl
  have hmax : ∀ S : Finset (Fin 2), F S ≤ F {0} := fun S ↦ by
    rw [hFeval S, hFeval {0}]
    by_cases h0S : (0 : Fin 2) ∈ S <;> simp [h0S]
  have hexp_eval : pmfExpect (stochasticGreedyPMF F 1 1) F = 1 / 2 := by
    rw [stochasticGreedyPMF_succ, stochasticGreedyPMF_zero, PMF.pure_bind,
      stochasticGreedyStep_def, pmfExpect_map, pmfExpect_uniformFinsetPMF]
    have hpool : (Finset.univ : Finset (Fin 2)) \ ∅ = Finset.univ := Finset.sdiff_empty
    have hcard : (Finset.univ : Finset (Fin 2)).card = 2 := by simp
    have hmin : min 1 ((Finset.univ : Finset (Fin 2)) \ ∅).card = 1 := by simp [hpool]
    have hstep_singleton : ∀ x : Fin 2,
        greedyPoolStep (fun i U ↦ F (insert i U)) ({x} : Finset (Fin 2)) ∅ = {x} := fun x ↦ by
      obtain ⟨m, hm, heq, _⟩ :=
        exists_mem_greedyPoolStep (score := fun i U ↦ F (insert i U)) (S := ∅)
          (Finset.singleton_nonempty x)
      rw [Finset.mem_singleton.mp hm] at heq
      simpa using heq
    rw [hmin]
    simp only [hpool, Finset.powersetCard_one, Finset.sum_map, Function.Embedding.coeFn_mk,
      Finset.card_map, hcard, Nat.cast_ofNat]
    rw [Fin.sum_univ_two, hstep_singleton 0, hstep_singleton 1, hFeval {0}, hFeval {1}]
    norm_num
  rcases exp_neg_one_bounds with ⟨he_lt_half, hgap_pos⟩
  have hF0_one : F {0} = 1 := by simp [hFeval {0}]
  refine ⟨⟨hε0, hε1⟩, hs_eq, hratio, hmax, hgap_pos, hexp_eval, ?_⟩
  rw [hexp_eval, hF0_one, mul_one]
  linarith

end Papers.arxiv_2203_04940
