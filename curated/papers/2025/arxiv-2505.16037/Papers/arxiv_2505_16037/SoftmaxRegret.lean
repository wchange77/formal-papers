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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Papers.arxiv_2505_16037.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Softmax-Weighted Surrogate Regret and Gradient Descent Convergence

Differentiable softmax-weighted surrogate regret, exact temperature-scaled softmax Jacobian and
expected-utility gradient, monotone strict ascent and global convergence of gradient descent to
the optimal utility, concentration of softmax probability mass on uniquely optimal treatments,
and counterexamples establishing the necessity of unique optimality and unconstrained per-query
logit expressivity, formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2505_16037.instanceSoftmaxRegret`: single-query softmax surrogate regret
  $\hat{Y}_x(t_x^*) - \langle \hat{Y}_x, \mathrm{softmax}_\tau(z) \rangle$.
- `Papers.arxiv_2505_16037.tempSoftmaxJacobian`,
  `Papers.arxiv_2505_16037.hasDerivAt_tempSoftmax_update`: Jacobian entries of
  $\mathrm{softmax}_\tau$ with exact $\tau^{-1}$ temperature scaling and coordinate derivative
  verification.
- `Papers.arxiv_2505_16037.softmaxUtilityGrad`,
  `Papers.arxiv_2505_16037.sum_tempSoftmaxJacobian_mul_eq_softmaxUtilityGrad`,
  `Papers.arxiv_2505_16037.hasDerivAt_simplexUtility_tempSoftmax_update`: gradient of the
  softmax-weighted utility inner product via $J_{\mathrm{softmax}}^\top \hat{Y}_x$.
- `Papers.arxiv_2505_16037.softmaxGradStep`,
  `Papers.arxiv_2505_16037.softmaxGradIter`,
  `Papers.arxiv_2505_16037.empiricalSoftmaxGradStep`,
  `Papers.arxiv_2505_16037.empiricalSoftmaxGradIter`: single-query and $n$-sample gradient
  descent iterates on the softmax surrogate regret objective.
- `Papers.arxiv_2505_16037.simplexUtility_le_softmaxGradStep`,
  `Papers.arxiv_2505_16037.simplexUtility_lt_softmaxGradStep`: unconditional monotonicity and
  strict one-step utility ascent whenever the current softmax utility is suboptimal.
- `Papers.arxiv_2505_16037.tendsto_simplexUtility_softmaxGradIter`,
  `Papers.arxiv_2505_16037.tendsto_softmaxSurrogateRegret_empiricalSoftmaxGradIter`,
  `Papers.arxiv_2505_16037.proposition_2_softmax_concentration`,
  `Papers.arxiv_2505_16037.eventually_isUniqueOptimalTreatment_empiricalSoftmaxGradIter`:
  global convergence of softmax-weighted utility to `optimalUtility`, vanishing surrogate regret,
  pointwise concentration of softmax weights on `tStar i`, and eventual greedy optimal routing.
- `Papers.arxiv_2505_16037.errata_prop2_tied_optimal_not_concentrating`,
  `Papers.arxiv_2505_16037.errata_prop2_affine_network_not_concentrating`: genuine-carrier
  counterexamples under tied optimal treatments and affine network parameterizations.

## Source correspondence

In `neurips_2024.tex` (`arXiv:2505.16037v1`):
- Section 2.2.1, Equations (5)–(8) & Proposition 2 (lines 263–310):
  `instanceSoftmaxRegret`, `empiricalSoftmaxGradStep`, `empiricalSoftmaxGradIter`,
  `proposition_2_softmax_concentration`,
  `eventually_optimalTreatment_empiricalSoftmaxGradIter`.
- Appendix A, Proposition 2 & Proof, Equations (17)–(27) (lines 814–874):
  `tempSoftmaxJacobian`, `hasDerivAt_tempSoftmax_update`, `softmaxUtilityGrad`,
  `sum_tempSoftmaxJacobian_mul_eq_softmaxUtilityGrad`,
  `hasDerivAt_simplexUtility_tempSoftmax_update`, `simplexUtility_lt_softmaxGradStep`,
  `tendsto_simplexUtility_softmaxGradIter`,
  `tendsto_simplexUtility_optimal_iff_tendsto_weights`,
  `tendsto_softmaxSurrogateRegret_empiricalSoftmaxGradIter`.

## Formalization Notes

Proposition 2 as stated omits (i) uniqueness of $t_i^* \in \arg\max_{t \in \mathcal{T}}
\hat{Y}_{x_i}(t)$ and (ii) unconstrained per-sample logit expressivity of $f$ at the sample
queries (as assumed in the Appendix A proof, which takes an independent gradient step in logit
space $\mathbb{R}^{|\mathcal{T}|}$ for each $f(x_i)$); also Equation (23) omits the $\tau^{-1}$
factor from differentiating $z_t / \tau$. See `errata_prop2_tied_optimal_not_concentrating`,
`errata_prop2_affine_network_not_concentrating`, and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2505_16037

open Convexity Filter WithLp

private lemma hasDerivAt_sum_finset {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {f' : ι → ℝ}
    {u₀ : ℝ} (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) u₀) :
    HasDerivAt (fun u ↦ ∑ i ∈ s, f i u) (∑ i ∈ s, f' i) u₀ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using hasDerivAt_const u₀ (0 : ℝ)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    refine ((hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun u ↦ Finset.sum_insert hi)

private lemma tendsto_sum_finset {ι α : Type*} {l : Filter α} (s : Finset ι) {f : ι → α → ℝ}
    {g : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (nhds (g i))) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (nhds (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (tendsto_const_nhds (x := (0 : ℝ)))
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-! ### Single-instance softmax surrogate regret and utility maximization equivalence -/

section SingleInstanceObjective

variable {X T : Type*} [Fintype T] [Nonempty T]

/-- Single-query softmax surrogate regret
$\hat{Y}_x(t_x^*) - \sum_{t \in \mathcal{T}} \mathrm{softmax}_\tau(z)_t \hat{Y}_x(t)$ at query
`x` and pre-softmax logit vector `z : T → ℝ`. -/
@[nolint defsWithUnderscore]
noncomputable def instanceSoftmaxRegret (τ : ℝ) (Y : X → T → ℝ) (x : X) (z : T → ℝ) : ℝ :=
  optimalUtility Y x - simplexUtility (Y x) (tempSoftmax τ z)

lemma instanceSoftmaxRegret_def (τ : ℝ) (Y : X → T → ℝ) (x : X) :
    instanceSoftmaxRegret τ Y x =
      fun z ↦ optimalUtility Y x - simplexUtility (Y x) (tempSoftmax τ z) := by
  rfl

@[simp, grind =]
lemma instanceSoftmaxRegret_apply (τ : ℝ) (Y : X → T → ℝ) (x : X) (z : T → ℝ) :
    instanceSoftmaxRegret τ Y x z =
      optimalUtility Y x - simplexUtility (Y x) (tempSoftmax τ z) := by
  rfl

/-- Single-query softmax surrogate regret is always nonnegative. -/
theorem instanceSoftmaxRegret_nonneg (τ : ℝ) (Y : X → T → ℝ) (x : X) (z : T → ℝ) :
    0 ≤ instanceSoftmaxRegret τ Y x z := by
  rw [instanceSoftmaxRegret_apply, sub_nonneg]
  exact simplexUtility_le_optimalUtility Y x (tempSoftmax τ z)

/-- Decomposition of the empirical `softmaxSurrogateRegret` as the sample average of
`instanceSoftmaxRegret`. -/
theorem softmaxSurrogateRegret_eq_sum_instanceSoftmaxRegret (τ : ℝ) {n : ℕ} (x : Fin n → X)
    (Y : X → T → ℝ) (f : X → T → ℝ) :
    softmaxSurrogateRegret τ x Y f =
      (n : ℝ)⁻¹ * ∑ i : Fin n, instanceSoftmaxRegret τ Y (x i) (f (x i)) := by
  rw [softmaxSurrogateRegret_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [instanceSoftmaxRegret_apply, simplexUtility_apply]

/-- Decreasing `instanceSoftmaxRegret` is equivalent to increasing the expected utility inner
product `simplexUtility (Y x) (tempSoftmax τ z)`. -/
theorem instanceSoftmaxRegret_le_iff (τ : ℝ) (Y : X → T → ℝ) (x : X) (z₁ z₂ : T → ℝ) :
    instanceSoftmaxRegret τ Y x z₂ ≤ instanceSoftmaxRegret τ Y x z₁ ↔
      simplexUtility (Y x) (tempSoftmax τ z₁) ≤ simplexUtility (Y x) (tempSoftmax τ z₂) := by
  rw [instanceSoftmaxRegret_apply, instanceSoftmaxRegret_apply, sub_le_sub_iff_left]

/-- Strictly decreasing `instanceSoftmaxRegret` is equivalent to strictly increasing the expected
utility inner product `simplexUtility (Y x) (tempSoftmax τ z)`. -/
theorem instanceSoftmaxRegret_lt_iff (τ : ℝ) (Y : X → T → ℝ) (x : X) (z₁ z₂ : T → ℝ) :
    instanceSoftmaxRegret τ Y x z₂ < instanceSoftmaxRegret τ Y x z₁ ↔
      simplexUtility (Y x) (tempSoftmax τ z₁) < simplexUtility (Y x) (tempSoftmax τ z₂) := by
  rw [instanceSoftmaxRegret_apply, instanceSoftmaxRegret_apply, sub_lt_sub_iff_left]

end SingleInstanceObjective

/-! ### Softmax Jacobian and gradient of the softmax-weighted utility -/

section SoftmaxJacobianAndGrad

variable {X T : Type*} [Fintype T] [Nonempty T]

/-- Jacobian entry $\frac{\partial \, \mathrm{softmax}_\tau(z)_t}{\partial z_s} =
\tau^{-1} \mathrm{softmax}_\tau(z)_t (\delta_{t,s} - \mathrm{softmax}_\tau(z)_s)$ of the
temperature-scaled softmax map `tempSoftmax τ`. -/
@[nolint defsWithUnderscore]
noncomputable def tempSoftmaxJacobian [DecidableEq T] (τ : ℝ) (z : T → ℝ) (t s : T) : ℝ :=
  τ⁻¹ * (tempSoftmax τ z).weights t * ((if t = s then 1 else 0) - (tempSoftmax τ z).weights s)

lemma tempSoftmaxJacobian_def [DecidableEq T] (τ : ℝ) (z : T → ℝ) :
    tempSoftmaxJacobian τ z = fun t s ↦
      τ⁻¹ * (tempSoftmax τ z).weights t *
        ((if t = s then 1 else 0) - (tempSoftmax τ z).weights s) := by
  rfl

@[simp, grind =]
lemma tempSoftmaxJacobian_apply [DecidableEq T] (τ : ℝ) (z : T → ℝ) (t s : T) :
    tempSoftmaxJacobian τ z t s =
      τ⁻¹ * (tempSoftmax τ z).weights t *
        ((if t = s then 1 else 0) - (tempSoftmax τ z).weights s) := by
  rfl

omit [Fintype T] [Nonempty T] in
private lemma hasDerivAt_exp_update_div [DecidableEq T] {τ : ℝ} (z : T → ℝ) (s r : T) :
    HasDerivAt (fun u : ℝ ↦ Real.exp (Function.update z s u r / τ))
      ((if r = s then 1 else 0) * (Real.exp (z s / τ) * τ⁻¹)) (z s) := by
  by_cases hrs : r = s
  · subst hrs
    simp only [Function.update_self, ite_true, one_mul]
    have hlin : HasDerivAt (fun u : ℝ ↦ u / τ) τ⁻¹ (z r) := by
      simpa [one_div] using (hasDerivAt_id (z r)).div_const τ
    exact hlin.exp
  · have hupd : (fun u : ℝ ↦ Real.exp (Function.update z s u r / τ)) =
        fun _ : ℝ ↦ Real.exp (z r / τ) := by
      ext u
      rw [Function.update_of_ne hrs]
    rw [hupd, ite_eq_right_iff.mpr fun h ↦ (hrs h).elim, zero_mul]
    exact hasDerivAt_const (z s) (Real.exp (z r / τ))

/-- Coordinate derivative of `(tempSoftmax τ z).weights t` with respect to logit coordinate
`z s`. -/
theorem hasDerivAt_tempSoftmax_update [DecidableEq T] (τ : ℝ) (z : T → ℝ)
    (t s : T) :
    HasDerivAt (fun u : ℝ ↦ (tempSoftmax τ (Function.update z s u)).weights t)
      (tempSoftmaxJacobian τ z t s) (z s) := by
  simp only [tempSoftmax_apply, tempSoftmaxJacobian_apply]
  have hnum := hasDerivAt_exp_update_div (τ := τ) z s t
  have hden : HasDerivAt (fun u : ℝ ↦ ∑ r : T, Real.exp (Function.update z s u r / τ))
      (Real.exp (z s / τ) * τ⁻¹) (z s) := by
    have hsum := hasDerivAt_sum_finset (Finset.univ : Finset T) fun r _ ↦
      hasDerivAt_exp_update_div (τ := τ) z s r
    simpa [Finset.sum_ite_eq', Finset.mem_univ] using hsum
  have hZpos : 0 < ∑ r : T, Real.exp (z r / τ) :=
    Finset.sum_exp_pos Finset.univ_nonempty (fun r ↦ z r / τ)
  have hZpos' : 0 < ∑ r : T, Real.exp (Function.update z s (z s) r / τ) := by
    simpa [Function.update_eq_self] using hZpos
  have hdiv := (hnum.div hden hZpos'.ne').congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl)
  convert hdiv using 1
  simp only [Function.update_eq_self]
  have hZne : (∑ r : T, Real.exp (z r / τ)) ≠ 0 := hZpos.ne'
  by_cases hts : t = s
  · subst hts
    simp only [ite_true]
    field_simp [hZne]
  · simp only [hts, ite_false]
    field_simp [hZne]
    ring

/-- Gradient coordinate $\frac{\partial}{\partial z_s} \langle \hat{Y}_x,
\mathrm{softmax}_\tau(z) \rangle = \tau^{-1} \mathrm{softmax}_\tau(z)_s (\hat{Y}_x(s) -
\langle \hat{Y}_x, \mathrm{softmax}_\tau(z) \rangle)$ of the softmax-weighted utility. -/
@[nolint defsWithUnderscore]
noncomputable def softmaxUtilityGrad (τ : ℝ) (Yx z : T → ℝ) (s : T) : ℝ :=
  τ⁻¹ * (tempSoftmax τ z).weights s * (Yx s - simplexUtility Yx (tempSoftmax τ z))

lemma softmaxUtilityGrad_def (τ : ℝ) (Yx z : T → ℝ) :
    softmaxUtilityGrad τ Yx z = fun s ↦
      τ⁻¹ * (tempSoftmax τ z).weights s * (Yx s - simplexUtility Yx (tempSoftmax τ z)) := by
  rfl

@[simp, grind =]
lemma softmaxUtilityGrad_apply (τ : ℝ) (Yx z : T → ℝ) (s : T) :
    softmaxUtilityGrad τ Yx z s =
      τ⁻¹ * (tempSoftmax τ z).weights s * (Yx s - simplexUtility Yx (tempSoftmax τ z)) := by
  rfl

/-- Jacobian-transpose identity $(J_{\mathrm{softmax}}(z)^\top \hat{Y}_x)_s =
\mathrm{softmaxUtilityGrad}_\tau(\hat{Y}_x, z)_s$. -/
theorem sum_tempSoftmaxJacobian_mul_eq_softmaxUtilityGrad [DecidableEq T] (τ : ℝ) (Yx z : T → ℝ)
    (s : T) :
    (∑ t : T, tempSoftmaxJacobian τ z t s * Yx t) = softmaxUtilityGrad τ Yx z s := by
  simp only [tempSoftmaxJacobian_apply, softmaxUtilityGrad_apply, simplexUtility_apply]
  have hcalc : ∀ t : T,
      τ⁻¹ * (tempSoftmax τ z).weights t *
          ((if t = s then 1 else 0) - (tempSoftmax τ z).weights s) * Yx t =
        (if t = s then τ⁻¹ * (tempSoftmax τ z).weights t * Yx t else 0) -
          τ⁻¹ * (tempSoftmax τ z).weights s * ((tempSoftmax τ z).weights t * Yx t) := by
    intro t
    by_cases hts : t = s <;> simp [hts] <;> ring
  simp_rw [hcalc, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    ← Finset.mul_sum, ← mul_sub]

/-- Coordinate derivative of the expected utility inner product
`simplexUtility Yx (tempSoftmax τ z)` along coordinate `z s`. -/
theorem hasDerivAt_simplexUtility_tempSoftmax_update [DecidableEq T] (τ : ℝ)
    (Yx z : T → ℝ) (s : T) :
    HasDerivAt (fun u : ℝ ↦ simplexUtility Yx (tempSoftmax τ (Function.update z s u)))
      (softmaxUtilityGrad τ Yx z s) (z s) := by
  simp only [simplexUtility_apply, ← sum_tempSoftmaxJacobian_mul_eq_softmaxUtilityGrad]
  exact hasDerivAt_sum_finset (Finset.univ : Finset T) fun t _ ↦
    (hasDerivAt_tempSoftmax_update τ z t s).mul_const (Yx t)

/-- Coordinate derivative of `instanceSoftmaxRegret τ Y x` along logit coordinate `z s`. -/
theorem hasDerivAt_instanceSoftmaxRegret_update [DecidableEq T] (τ : ℝ)
    (Y : X → T → ℝ) (x : X) (z : T → ℝ) (s : T) :
    HasDerivAt (fun u : ℝ ↦ instanceSoftmaxRegret τ Y x (Function.update z s u))
      (-softmaxUtilityGrad τ (Y x) z s) (z s) := by
  have h := ((hasDerivAt_const (z s) (optimalUtility Y x)).sub
    (hasDerivAt_simplexUtility_tempSoftmax_update τ (Y x) z s)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl)
  rw [zero_sub] at h
  exact h

end SoftmaxJacobianAndGrad

/-! ### Gradient descent iterates on single-instance and empirical softmax surrogate regret -/

section GradientIterates

variable {X T : Type*} [Fintype T] [Nonempty T]

/-- One step of gradient descent with learning rate `η` on the single-instance softmax surrogate
regret (equivalently gradient ascent on `simplexUtility Yx (tempSoftmax τ ·)`). -/
@[nolint defsWithUnderscore]
noncomputable def softmaxGradStep (τ η : ℝ) (Yx z : T → ℝ) : T → ℝ :=
  fun t ↦ z t + η * softmaxUtilityGrad τ Yx z t

lemma softmaxGradStep_def (τ η : ℝ) (Yx z : T → ℝ) :
    softmaxGradStep τ η Yx z = fun t ↦ z t + η * softmaxUtilityGrad τ Yx z t := by
  rfl

@[simp, grind =]
lemma softmaxGradStep_apply (τ η : ℝ) (Yx z : T → ℝ) (t : T) :
    softmaxGradStep τ η Yx z t = z t + η * softmaxUtilityGrad τ Yx z t := by
  rfl

/-- `k`-step iterate of `softmaxGradStep τ η Yx` starting from initial logits `z₀`. -/
@[nolint defsWithUnderscore]
noncomputable def softmaxGradIter (τ η : ℝ) (Yx z₀ : T → ℝ) (k : ℕ) : T → ℝ :=
  (softmaxGradStep τ η Yx)^[k] z₀

lemma softmaxGradIter_def (τ η : ℝ) (Yx z₀ : T → ℝ) (k : ℕ) :
    softmaxGradIter τ η Yx z₀ k = (softmaxGradStep τ η Yx)^[k] z₀ := by
  rfl

@[simp, grind =]
lemma softmaxGradIter_zero (τ η : ℝ) (Yx z₀ : T → ℝ) :
    softmaxGradIter τ η Yx z₀ 0 = z₀ := by
  rfl

@[simp, grind =]
lemma softmaxGradIter_succ (τ η : ℝ) (Yx z₀ : T → ℝ) (k : ℕ) :
    softmaxGradIter τ η Yx z₀ (k + 1) =
      softmaxGradStep τ η Yx (softmaxGradIter τ η Yx z₀ k) :=
  Function.iterate_succ_apply' (softmaxGradStep τ η Yx) k z₀

/-- One step of gradient descent with learning rate `η` on the `n`-sample empirical objective
`softmaxSurrogateRegret τ x Y` over unconstrained tabular logit policies `f : X → T → ℝ`. -/
@[nolint defsWithUnderscore]
noncomputable def empiricalSoftmaxGradStep (τ η : ℝ) {n : ℕ} (x : Fin n → X) (Y : X → T → ℝ)
    (f : X → T → ℝ) : X → T → ℝ :=
  fun q t ↦ f q t + η * (n : ℝ)⁻¹ *
    ∑ j ∈ ({j : Fin n | x j = q}.toFinite.toFinset),
      softmaxUtilityGrad τ (Y (x j)) (f (x j)) t

lemma empiricalSoftmaxGradStep_def (τ η : ℝ) {n : ℕ} (x : Fin n → X) (Y : X → T → ℝ)
    (f : X → T → ℝ) :
    empiricalSoftmaxGradStep τ η x Y f =
      fun q t ↦ f q t + η * (n : ℝ)⁻¹ *
        ∑ j ∈ ({j : Fin n | x j = q}.toFinite.toFinset),
          softmaxUtilityGrad τ (Y (x j)) (f (x j)) t := by
  rfl

@[simp, grind =]
lemma empiricalSoftmaxGradStep_apply (τ η : ℝ) {n : ℕ} (x : Fin n → X) (Y : X → T → ℝ)
    (f : X → T → ℝ) (q : X) (t : T) :
    empiricalSoftmaxGradStep τ η x Y f q t =
      f q t + η * (n : ℝ)⁻¹ *
        ∑ j ∈ ({j : Fin n | x j = q}.toFinite.toFinset),
          softmaxUtilityGrad τ (Y (x j)) (f (x j)) t := by
  rfl

/-- Coordinate derivative of `softmaxSurrogateRegret τ x Y` with respect to tabular logit
`f q s`. -/
theorem hasDerivAt_softmaxSurrogateRegret_update [DecidableEq X] [DecidableEq T] (τ : ℝ)
    {n : ℕ} (x : Fin n → X) (Y : X → T → ℝ) (f : X → T → ℝ) (q : X) (s : T) :
    HasDerivAt
      (fun u : ℝ ↦ softmaxSurrogateRegret τ x Y (Function.update f q (Function.update (f q) s u)))
      (-(n : ℝ)⁻¹ * ∑ j ∈ ({j : Fin n | x j = q}.toFinite.toFinset),
        softmaxUtilityGrad τ (Y (x j)) (f (x j)) s)
      (f q s) := by
  simp_rw [softmaxSurrogateRegret_eq_sum_instanceSoftmaxRegret]
  have hterm : ∀ j : Fin n,
      HasDerivAt
        (fun u : ℝ ↦
          instanceSoftmaxRegret τ Y (x j)
            (Function.update f q (Function.update (f q) s u) (x j)))
        (if x j = q then -softmaxUtilityGrad τ (Y (x j)) (f (x j)) s else 0) (f q s) := by
    intro j
    by_cases hxj : x j = q
    · subst hxj
      simp only [Function.update_self, ite_true]
      exact hasDerivAt_instanceSoftmaxRegret_update τ Y (x j) (f (x j)) s
    · have hconst :
        (fun u : ℝ ↦
          instanceSoftmaxRegret τ Y (x j)
            (Function.update f q (Function.update (f q) s u) (x j))) =
          fun _ : ℝ ↦ instanceSoftmaxRegret τ Y (x j) (f (x j)) := by
        ext u
        rw [Function.update_of_ne hxj]
      rw [hconst, ite_eq_right_iff.mpr fun h ↦ (hxj h).elim]
      exact hasDerivAt_const (f q s) _
  have hsum := (hasDerivAt_sum_finset (Finset.univ : Finset (Fin n)) fun j _ ↦ hterm j).const_mul
    (n : ℝ)⁻¹
  have hd : (n : ℝ)⁻¹ * (∑ i : Fin n,
        if x i = q then -softmaxUtilityGrad τ (Y (x i)) (f (x i)) s else 0) =
      -(n : ℝ)⁻¹ * ∑ j ∈ ({j : Fin n | x j = q}.toFinite.toFinset),
        softmaxUtilityGrad τ (Y (x j)) (f (x j)) s := by
    have hfilt : (Finset.univ.filter (fun i : Fin n ↦ x i = q)) =
        {j : Fin n | x j = q}.toFinite.toFinset := by
      ext j
      simp
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, hfilt, Finset.sum_neg_distrib]
    ring
  rw [← hd]
  exact hsum

/-- `k`-step iterate of `empiricalSoftmaxGradStep τ η x Y` starting from initial policy `f₀`. -/
@[nolint defsWithUnderscore]
noncomputable def empiricalSoftmaxGradIter (τ η : ℝ) {n : ℕ} (x : Fin n → X) (Y : X → T → ℝ)
    (f₀ : X → T → ℝ) (k : ℕ) : X → T → ℝ :=
  (empiricalSoftmaxGradStep τ η x Y)^[k] f₀

lemma empiricalSoftmaxGradIter_def (τ η : ℝ) {n : ℕ} (x : Fin n → X) (Y : X → T → ℝ)
    (f₀ : X → T → ℝ) (k : ℕ) :
    empiricalSoftmaxGradIter τ η x Y f₀ k = (empiricalSoftmaxGradStep τ η x Y)^[k] f₀ := by
  rfl

@[simp, grind =]
lemma empiricalSoftmaxGradIter_zero (τ η : ℝ) {n : ℕ} (x : Fin n → X) (Y : X → T → ℝ)
    (f₀ : X → T → ℝ) :
    empiricalSoftmaxGradIter τ η x Y f₀ 0 = f₀ := by
  rfl

@[simp, grind =]
lemma empiricalSoftmaxGradIter_succ (τ η : ℝ) {n : ℕ} (x : Fin n → X) (Y : X → T → ℝ)
    (f₀ : X → T → ℝ) (k : ℕ) :
    empiricalSoftmaxGradIter τ η x Y f₀ (k + 1) =
      empiricalSoftmaxGradStep τ η x Y (empiricalSoftmaxGradIter τ η x Y f₀ k) :=
  Function.iterate_succ_apply' (empiricalSoftmaxGradStep τ η x Y) k f₀

/-- Pointwise decoupling of `empiricalSoftmaxGradStep` at any query `q : X` into `softmaxGradStep`
with multiplicity-rescaled step size. -/
theorem empiricalSoftmaxGradStep_eq_softmaxGradStep (τ η : ℝ) {n : ℕ} (x : Fin n → X)
    (Y : X → T → ℝ) (f : X → T → ℝ) (q : X) :
    empiricalSoftmaxGradStep τ η x Y f q =
      softmaxGradStep τ
        (η * (({j : Fin n | x j = q}.toFinite.toFinset).card : ℝ) / n)
        (Y q) (f q) := by
  ext t
  rw [empiricalSoftmaxGradStep_apply, softmaxGradStep_apply]
  have hsum :
      (∑ j ∈ ({j : Fin n | x j = q}.toFinite.toFinset),
        softmaxUtilityGrad τ (Y (x j)) (f (x j)) t) =
        (({j : Fin n | x j = q}.toFinite.toFinset).card : ℝ) *
          softmaxUtilityGrad τ (Y q) (f q) t := by
    have hcongr :
        (∑ j ∈ ({j : Fin n | x j = q}.toFinite.toFinset),
          softmaxUtilityGrad τ (Y (x j)) (f (x j)) t) =
          ∑ _j ∈ ({j : Fin n | x j = q}.toFinite.toFinset),
            softmaxUtilityGrad τ (Y q) (f q) t := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hxj : x j = q := by simpa using hj
      rw [hxj]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  rw [hsum, div_eq_mul_inv]
  ring

/-- Pointwise decoupling of `empiricalSoftmaxGradIter` at any query `q : X` into `softmaxGradIter`
with multiplicity-rescaled step size. -/
theorem empiricalSoftmaxGradIter_eq_softmaxGradIter (τ η : ℝ) {n : ℕ} (x : Fin n → X)
    (Y : X → T → ℝ) (f₀ : X → T → ℝ) (k : ℕ) (q : X) :
    empiricalSoftmaxGradIter τ η x Y f₀ k q =
      softmaxGradIter τ
        (η * (({j : Fin n | x j = q}.toFinite.toFinset).card : ℝ) / n)
        (Y q) (f₀ q) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [empiricalSoftmaxGradIter_succ, empiricalSoftmaxGradStep_eq_softmaxGradStep, ih,
      softmaxGradIter_succ]

/-- Over injective sample queries `x : Fin n → X`, `empiricalSoftmaxGradIter` at each sample `x i`
coincides with `softmaxGradIter` at effective learning rate `η / n`. -/
theorem empiricalSoftmaxGradIter_apply_of_injective (τ η : ℝ) {n : ℕ} {x : Fin n → X}
    (hx : Function.Injective x) (Y : X → T → ℝ) (f₀ : X → T → ℝ) (k : ℕ) (i : Fin n) :
    empiricalSoftmaxGradIter τ η x Y f₀ k (x i) =
      softmaxGradIter τ (η / n) (Y (x i)) (f₀ (x i)) k := by
  rw [empiricalSoftmaxGradIter_eq_softmaxGradIter]
  have hcard : ({j : Fin n | x j = x i}.toFinite.toFinset) = {i} := by
    ext j
    simp [hx.eq_iff]
  rw [hcard, Finset.card_singleton, Nat.cast_one, mul_one]

end GradientIterates

/-! ### Monotonicity, strict ascent, and global convergence of softmax gradient descent -/

section ConvergenceProof

variable {X T : Type*} [Fintype T] [Nonempty T]

private lemma mul_exp_sub_one_ge_quad {c B w : ℝ} (hc : 0 < c) (hB : 0 ≤ B) (hw : |w| ≤ B) :
    c * Real.exp (-(c * B)) * w ^ 2 ≤ w * (Real.exp (c * w) - 1) := by
  rcases le_total 0 w with hw0 | hw0
  · have hexp : c * w ≤ Real.exp (c * w) - 1 := by linarith [Real.add_one_le_exp (c * w)]
    have h1 : c * w ^ 2 ≤ w * (Real.exp (c * w) - 1) := by
      nlinarith [mul_le_mul_of_nonneg_left hexp hw0]
    have hexpB : Real.exp (-(c * B)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    calc
      c * Real.exp (-(c * B)) * w ^ 2 = Real.exp (-(c * B)) * (c * w ^ 2) := by ring
      _ ≤ 1 * (c * w ^ 2) := mul_le_mul_of_nonneg_right hexpB (mul_nonneg hc.le (sq_nonneg w))
      _ ≤ w * (Real.exp (c * w) - 1) := by linarith
  · set y : ℝ := -(c * w)
    have hy0 : 0 ≤ y := by dsimp [y]; nlinarith
    have hyB : -(c * B) ≤ -y := by dsimp [y]; nlinarith [(neg_le_abs w).trans hw]
    have hexp_y : y ≤ Real.exp y - 1 := by linarith [Real.add_one_le_exp y]
    have hid : 1 - Real.exp (-y) = Real.exp (-y) * (Real.exp y - 1) := by
      rw [mul_sub, mul_one, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hlow : Real.exp (-(c * B)) * y ≤ 1 - Real.exp (-y) := by
      rw [hid]
      exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hyB) hy0).trans
        (mul_le_mul_of_nonneg_left hexp_y (Real.exp_pos (-y)).le)
    have hmul := mul_le_mul_of_nonneg_left hlow (neg_nonneg.mpr hw0)
    have hcw : c * w = -y := by dsimp [y]; ring
    rw [hcw]
    calc
      c * Real.exp (-(c * B)) * w ^ 2 = (-w) * (Real.exp (-(c * B)) * y) := by dsimp [y]; ring
      _ ≤ (-w) * (1 - Real.exp (-y)) := hmul
      _ = w * (Real.exp (-y) - 1) := by ring

private lemma tempSoftmax_softmaxGradStep_weights {τ η : ℝ} (hτ : 0 < τ) (Yx z : T → ℝ) (t : T) :
    (tempSoftmax τ (softmaxGradStep τ η Yx z)).weights t =
      (tempSoftmax τ z).weights t *
        Real.exp ((η / τ ^ 2) *
          ((tempSoftmax τ z).weights t * (Yx t - simplexUtility Yx (tempSoftmax τ z)))) /
        ∑ s : T, (tempSoftmax τ z).weights s *
          Real.exp ((η / τ ^ 2) *
            ((tempSoftmax τ z).weights s * (Yx s - simplexUtility Yx (tempSoftmax τ z)))) := by
  have hτne : τ ≠ 0 := hτ.ne'
  set Z : ℝ := ∑ s : T, Real.exp (z s / τ)
  have hZne : Z ≠ 0 := (Finset.sum_exp_pos Finset.univ_nonempty (fun s ↦ z s / τ)).ne'
  have hexp : ∀ r : T,
      Real.exp (softmaxGradStep τ η Yx z r / τ) =
        Z * ((tempSoftmax τ z).weights r *
          Real.exp ((η / τ ^ 2) *
            ((tempSoftmax τ z).weights r * (Yx r - simplexUtility Yx (tempSoftmax τ z))))) := by
    intro r
    have harg : softmaxGradStep τ η Yx z r / τ =
        z r / τ + (η / τ ^ 2) *
          ((tempSoftmax τ z).weights r * (Yx r - simplexUtility Yx (tempSoftmax τ z))) := by
      rw [softmaxGradStep_apply, softmaxUtilityGrad_apply]; field_simp [hτne]
    rw [harg, Real.exp_add, tempSoftmax_apply]
    change Real.exp (z r / τ) * _ = Z * ((Real.exp (z r / τ) / Z) * _)
    field_simp [hZne]
  rw [tempSoftmax_apply]
  simp_rw [hexp, ← Finset.mul_sum]
  exact mul_div_mul_left _ _ hZne

private lemma simplexUtility_softmaxGradStep_sub_eq {τ η : ℝ} (hτ : 0 < τ) (Yx z : T → ℝ) :
    simplexUtility Yx (tempSoftmax τ (softmaxGradStep τ η Yx z)) -
        simplexUtility Yx (tempSoftmax τ z) =
      (∑ t : T,
        ((tempSoftmax τ z).weights t * (Yx t - simplexUtility Yx (tempSoftmax τ z))) *
          (Real.exp ((η / τ ^ 2) *
            ((tempSoftmax τ z).weights t * (Yx t - simplexUtility Yx (tempSoftmax τ z)))) - 1)) /
        ∑ s : T, (tempSoftmax τ z).weights s *
          Real.exp ((η / τ ^ 2) *
            ((tempSoftmax τ z).weights s * (Yx s - simplexUtility Yx (tempSoftmax τ z)))) := by
  set p := tempSoftmax τ z
  set Φ := simplexUtility Yx p
  set u : T → ℝ := fun t ↦ p.weights t * (Yx t - Φ)
  set c : ℝ := η / τ ^ 2
  set D : ℝ := ∑ s : T, p.weights s * Real.exp (c * u s)
  have hDpos : 0 < D := by
    obtain ⟨t₀⟩ := ‹Nonempty T›
    refine Finset.sum_pos' (fun s _ ↦ mul_nonneg (p.weights_nonneg s) (Real.exp_pos _).le)
      ⟨t₀, Finset.mem_univ t₀, mul_pos (tempSoftmax_pos τ z t₀) (Real.exp_pos _)⟩
  have hsum_u : ∑ t : T, u t = 0 := by
    dsimp [u, Φ]
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, p.total_of_fintype, one_mul,
      simplexUtility_apply, sub_self]
  rw [simplexUtility_apply]
  simp_rw [tempSoftmax_softmaxGradStep_weights hτ Yx z]
  change (∑ t : T, (p.weights t * Real.exp (c * u t) / D) * Yx t) - Φ =
    (∑ t : T, u t * (Real.exp (c * u t) - 1)) / D
  have h1 : (∑ t : T, (p.weights t * Real.exp (c * u t) / D) * Yx t) =
      (∑ t : T, p.weights t * Real.exp (c * u t) * Yx t) / D := by
    simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
  rw [h1]
  have hDne : D ≠ 0 := hDpos.ne'
  field_simp [hDne]
  have hDΦ : D * Φ = ∑ t : T, p.weights t * Real.exp (c * u t) * Φ := Finset.sum_mul _ _ _
  have hcongr : ∀ t : T,
      p.weights t * Real.exp (c * u t) * Yx t - p.weights t * Real.exp (c * u t) * Φ =
        u t * (Real.exp (c * u t) - 1) + u t := fun t ↦ by dsimp [u]; ring
  rw [hDΦ, ← Finset.sum_sub_distrib]
  simp_rw [hcongr, Finset.sum_add_distrib, hsum_u, add_zero]

/-- Quantitative one-step utility ascent bound for `softmaxGradStep` for every `0 < τ` and
`0 < η`. -/
theorem simplexUtility_softmaxGradStep_sub_ge {τ η : ℝ} (hτ : 0 < τ) (hη : 0 < η)
    (Yx z : T → ℝ) :
    (η / τ ^ 2) * Real.exp (-(2 * (η / τ ^ 2) * (2 * maxAbsUtility Yx))) *
        (∑ t : T,
          ((tempSoftmax τ z).weights t * (Yx t - simplexUtility Yx (tempSoftmax τ z))) ^ 2) ≤
      simplexUtility Yx (tempSoftmax τ (softmaxGradStep τ η Yx z)) -
        simplexUtility Yx (tempSoftmax τ z) := by
  set p := tempSoftmax τ z
  set Φ := simplexUtility Yx p
  set u : T → ℝ := fun t ↦ p.weights t * (Yx t - Φ)
  set c : ℝ := η / τ ^ 2
  set B : ℝ := 2 * maxAbsUtility Yx
  have hc : 0 < c := div_pos hη (sq_pos_of_pos hτ)
  have hB : 0 ≤ B := mul_nonneg zero_le_two (maxAbsUtility_nonneg Yx)
  have hΦ_abs : |Φ| ≤ maxAbsUtility Yx := by
    dsimp [Φ]; rw [simplexUtility_apply]
    calc
      |∑ t : T, p.weights t * Yx t| ≤ ∑ t : T, |p.weights t * Yx t| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = ∑ t : T, p.weights t * |Yx t| := Finset.sum_congr rfl fun t _ ↦ by
          rw [abs_mul, abs_of_nonneg (p.weights_nonneg t)]
      _ ≤ ∑ t : T, p.weights t * maxAbsUtility Yx := Finset.sum_le_sum fun t _ ↦
          mul_le_mul_of_nonneg_left (abs_le_maxAbsUtility Yx t) (p.weights_nonneg t)
      _ = maxAbsUtility Yx := by rw [← Finset.sum_mul, p.total_of_fintype, one_mul]
  have hu_abs : ∀ t : T, |u t| ≤ B := fun t ↦ by
    dsimp [u, B]; rw [abs_mul, abs_of_nonneg (p.weights_nonneg t)]
    have hdiff : |Yx t - Φ| ≤ 2 * maxAbsUtility Yx := by
      linarith [abs_sub (Yx t) Φ, abs_le_maxAbsUtility Yx t, hΦ_abs]
    simpa using mul_le_mul (p.weights_apply_le_one t) hdiff (abs_nonneg _) zero_le_one
  have hnum_ge : c * Real.exp (-(c * B)) * (∑ t : T, (u t) ^ 2) ≤
      ∑ t : T, u t * (Real.exp (c * u t) - 1) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun t _ ↦ mul_exp_sub_one_ge_quad hc hB (hu_abs t)
  set D : ℝ := ∑ s : T, p.weights s * Real.exp (c * u s)
  have hDpos : 0 < D := by
    obtain ⟨t₀⟩ := ‹Nonempty T›
    refine Finset.sum_pos' (fun s _ ↦ mul_nonneg (p.weights_nonneg s) (Real.exp_pos _).le)
      ⟨t₀, Finset.mem_univ t₀, mul_pos (tempSoftmax_pos τ z t₀) (Real.exp_pos _)⟩
  have hDle : D ≤ Real.exp (c * B) := by
    calc
      D ≤ ∑ s : T, p.weights s * Real.exp (c * B) := Finset.sum_le_sum fun s _ ↦
          mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr
              (mul_le_mul_of_nonneg_left ((le_abs_self (u s)).trans (hu_abs s)) hc.le))
            (p.weights_nonneg s)
      _ = Real.exp (c * B) := by rw [← Finset.sum_mul, p.total_of_fintype, one_mul]
  rw [simplexUtility_softmaxGradStep_sub_eq hτ Yx z]
  change c * Real.exp (-(2 * c * B)) * (∑ t : T, (u t) ^ 2) ≤
    (∑ t : T, u t * (Real.exp (c * u t) - 1)) / D
  have hnonneg : 0 ≤ c * Real.exp (-(c * B)) * (∑ t : T, (u t) ^ 2) :=
    mul_nonneg (mul_nonneg hc.le (Real.exp_pos _).le)
      (Finset.sum_nonneg fun t _ ↦ sq_nonneg (u t))
  have hsplit : c * Real.exp (-(2 * c * B)) * (∑ t : T, (u t) ^ 2) =
      (c * Real.exp (-(c * B)) * (∑ t : T, (u t) ^ 2)) / Real.exp (c * B) := by
    rw [eq_div_iff (Real.exp_pos _).ne']
    have hexp : Real.exp (-(2 * c * B)) * Real.exp (c * B) = Real.exp (-(c * B)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc
      c * Real.exp (-(2 * c * B)) * (∑ t : T, (u t) ^ 2) * Real.exp (c * B)
        = c * (Real.exp (-(2 * c * B)) * Real.exp (c * B)) * (∑ t : T, (u t) ^ 2) := by ring
      _ = c * Real.exp (-(c * B)) * (∑ t : T, (u t) ^ 2) := by rw [hexp]
  exact (hsplit.trans_le (div_le_div_of_nonneg_left hnonneg hDpos hDle)).trans
    (div_le_div_of_nonneg_right hnum_ge hDpos.le)

/-- Every gradient descent step `softmaxGradStep τ η Yx` with `0 < τ` and `0 < η` monotonically
increases `simplexUtility Yx (tempSoftmax τ ·)`. -/
theorem simplexUtility_le_softmaxGradStep {τ η : ℝ} (hτ : 0 < τ) (hη : 0 < η) (Yx z : T → ℝ) :
    simplexUtility Yx (tempSoftmax τ z) ≤
      simplexUtility Yx (tempSoftmax τ (softmaxGradStep τ η Yx z)) := by
  have h := simplexUtility_softmaxGradStep_sub_ge hτ hη Yx z
  have h0 : 0 ≤ (η / τ ^ 2) * Real.exp (-(2 * (η / τ ^ 2) * (2 * maxAbsUtility Yx))) *
      (∑ t : T,
        ((tempSoftmax τ z).weights t * (Yx t - simplexUtility Yx (tempSoftmax τ z))) ^ 2) :=
    mul_nonneg (mul_nonneg (div_pos hη (sq_pos_of_pos hτ)).le (Real.exp_pos _).le)
      (Finset.sum_nonneg fun t _ ↦ sq_nonneg _)
  linarith

/-- Because `tempSoftmax τ z` assigns strictly positive probability to every treatment, its
expected utility is strictly below `optimalUtility Y x` if and only if `Y x` is not constant
across treatments. -/
theorem simplexUtility_tempSoftmax_lt_optimalUtility_iff (τ : ℝ) (Y : X → T → ℝ) (x : X)
    (z : T → ℝ) :
    simplexUtility (Y x) (tempSoftmax τ z) < optimalUtility Y x ↔
      ∃ t₁ t₂ : T, Y x t₁ ≠ Y x t₂ := by
  obtain ⟨tStar, hopt⟩ := exists_isOptimalTreatment Y x
  have htStar : Y x tStar = optimalUtility Y x := isOptimalTreatment_iff_eq_optimalUtility.mp hopt
  have hdecomp : optimalUtility Y x - simplexUtility (Y x) (tempSoftmax τ z) =
      ∑ t : T, (tempSoftmax τ z).weights t * (optimalUtility Y x - Y x t) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      (tempSoftmax τ z).total_of_fintype, one_mul, simplexUtility_apply]
  refine ⟨fun hlt ↦ ?_, fun ⟨t₁, t₂, hne⟩ ↦ ?_⟩
  · by_contra hall
    push Not at hall
    have hzero : optimalUtility Y x - simplexUtility (Y x) (tempSoftmax τ z) = 0 := by
      rw [hdecomp]
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      rw [← htStar, hall t tStar, sub_self, mul_zero]
    linarith
  · have hex : ∃ t : T, Y x t < optimalUtility Y x := by
      by_cases h1 : Y x t₁ = optimalUtility Y x
      · exact ⟨t₂, lt_of_le_of_ne (le_optimalUtility Y x t₂) fun h2 ↦ hne (h1.trans h2.symm)⟩
      · exact ⟨t₁, lt_of_le_of_ne (le_optimalUtility Y x t₁) h1⟩
    obtain ⟨t, ht⟩ := hex
    have hpos : 0 < optimalUtility Y x - simplexUtility (Y x) (tempSoftmax τ z) := by
      rw [hdecomp]
      exact Finset.sum_pos'
        (fun s _ ↦ mul_nonneg ((tempSoftmax τ z).weights_nonneg s)
          (sub_nonneg.mpr (le_optimalUtility Y x s)))
        ⟨t, Finset.mem_univ t, mul_pos (tempSoftmax_pos τ z t) (sub_pos.mpr ht)⟩
    linarith

/-- Whenever `simplexUtility (Y x) (tempSoftmax τ z) < optimalUtility Y x`, one step of
`softmaxGradStep` strictly increases the expected utility. -/
theorem simplexUtility_lt_softmaxGradStep {τ η : ℝ} (hτ : 0 < τ) (hη : 0 < η) (Y : X → T → ℝ)
    (x : X) (z : T → ℝ)
    (hsub : simplexUtility (Y x) (tempSoftmax τ z) < optimalUtility Y x) :
    simplexUtility (Y x) (tempSoftmax τ z) <
      simplexUtility (Y x) (tempSoftmax τ (softmaxGradStep τ η (Y x) z)) := by
  obtain ⟨tStar, hopt⟩ := exists_isOptimalTreatment Y x
  have htStar : Y x tStar = optimalUtility Y x := isOptimalTreatment_iff_eq_optimalUtility.mp hopt
  have hutStar : 0 < (tempSoftmax τ z).weights tStar *
      (Y x tStar - simplexUtility (Y x) (tempSoftmax τ z)) :=
    mul_pos (tempSoftmax_pos τ z tStar) (by linarith)
  have hsum_pos : 0 < ∑ t : T,
      ((tempSoftmax τ z).weights t *
        (Y x t - simplexUtility (Y x) (tempSoftmax τ z))) ^ 2 :=
    Finset.sum_pos' (fun t _ ↦ sq_nonneg _)
      ⟨tStar, Finset.mem_univ tStar, sq_pos_of_pos hutStar⟩
  have hκ : 0 < (η / τ ^ 2) *
      Real.exp (-(2 * (η / τ ^ 2) * (2 * maxAbsUtility (Y x)))) :=
    mul_pos (div_pos hη (sq_pos_of_pos hτ)) (Real.exp_pos _)
  linarith [simplexUtility_softmaxGradStep_sub_ge hτ hη (Y x) z, mul_pos hκ hsum_pos]

/-- Strict one-step utility ascent holds at iteration `k` whenever the `k`-th softmax distribution
is strictly suboptimal. -/
theorem simplexUtility_softmaxGradIter_lt_succ {τ η : ℝ} (hτ : 0 < τ) (hη : 0 < η)
    (Y : X → T → ℝ) (x : X) (z₀ : T → ℝ) (k : ℕ)
    (hsub : simplexUtility (Y x) (tempSoftmax τ (softmaxGradIter τ η (Y x) z₀ k)) <
      optimalUtility Y x) :
    simplexUtility (Y x) (tempSoftmax τ (softmaxGradIter τ η (Y x) z₀ k)) <
      simplexUtility (Y x) (tempSoftmax τ (softmaxGradIter τ η (Y x) z₀ (k + 1))) := by
  rw [softmaxGradIter_succ]
  exact simplexUtility_lt_softmaxGradStep hτ hη Y x _ hsub

/-- Whenever `Y x` is not constant across treatments, `softmaxGradIter` strictly increases the
expected utility at every iteration `k : ℕ`. -/
theorem simplexUtility_softmaxGradIter_lt_succ_of_ne {τ η : ℝ} (hτ : 0 < τ) (hη : 0 < η)
    (Y : X → T → ℝ) (x : X) (z₀ : T → ℝ) (hne : ∃ t₁ t₂ : T, Y x t₁ ≠ Y x t₂) (k : ℕ) :
    simplexUtility (Y x) (tempSoftmax τ (softmaxGradIter τ η (Y x) z₀ k)) <
      simplexUtility (Y x) (tempSoftmax τ (softmaxGradIter τ η (Y x) z₀ (k + 1))) :=
  simplexUtility_softmaxGradIter_lt_succ hτ hη Y x z₀ k
    ((simplexUtility_tempSoftmax_lt_optimalUtility_iff τ Y x _).mpr hne)

/-- The sequence of expected utilities along `softmaxGradIter` is monotone non-decreasing. -/
theorem monotone_simplexUtility_softmaxGradIter {τ η : ℝ} (hτ : 0 < τ) (hη : 0 < η)
    (Yx z₀ : T → ℝ) :
    Monotone (fun k ↦ simplexUtility Yx (tempSoftmax τ (softmaxGradIter τ η Yx z₀ k))) :=
  monotone_nat_of_le_succ fun k ↦ by
    rw [softmaxGradIter_succ]; exact simplexUtility_le_softmaxGradStep hτ hη Yx _

private lemma tempSoftmax_weights_eq_mul_exp {τ : ℝ} (z : T → ℝ) (s r : T) :
    (tempSoftmax τ z).weights s =
      (tempSoftmax τ z).weights r * Real.exp ((z s - z r) / τ) := by
  rw [tempSoftmax_apply, tempSoftmax_apply, sub_div, Real.exp_sub]
  have hne : Real.exp (z r / τ) ≠ 0 := (Real.exp_pos _).ne'
  have hZne : (∑ t : T, Real.exp (z t / τ)) ≠ 0 :=
    (Finset.sum_exp_pos Finset.univ_nonempty (fun t ↦ z t / τ)).ne'
  field_simp [hne, hZne]

omit [Nonempty T] in
private lemma gap_le_sum_neg_sub_optimal {Yx : T → ℝ} (p : StdSimplex ℝ T) {Φ_lim : ℝ}
    {tStar : T} (htStar : Φ_lim < Yx tStar) :
    Φ_lim - simplexUtility Yx p ≤
      (∑ s ∈ ({s : T | Yx s < Φ_lim}.toFinite.toFinset),
        p.weights s * (Φ_lim - Yx s)) -
        p.weights tStar * (Yx tStar - Φ_lim) := by
  classical
  set S_neg := {s : T | Yx s < Φ_lim}.toFinite.toFinset
  have htStar_not_mem : tStar ∉ S_neg := by simp [S_neg, not_lt.mpr htStar.le]
  have hdecomp : Φ_lim - simplexUtility Yx p = ∑ t : T, p.weights t * (Φ_lim - Yx t) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, p.total_of_fintype, one_mul,
      simplexUtility_apply]
  have hle : (∑ t : T, p.weights t * (Φ_lim - Yx t)) ≤
      ∑ t ∈ insert tStar S_neg, p.weights t * (Φ_lim - Yx t) := by
    rw [← Finset.sum_sdiff (Finset.subset_univ (insert tStar S_neg))]
    have hrest : ∑ t ∈ Finset.univ \ insert tStar S_neg, p.weights t * (Φ_lim - Yx t) ≤ 0 := by
      refine Finset.sum_nonpos fun t ht ↦ ?_
      have hnot : t ∉ S_neg := fun hmem ↦
        (Finset.mem_sdiff.mp ht).2 (Finset.mem_insert_of_mem hmem)
      exact mul_nonpos_of_nonneg_of_nonpos (p.weights_nonneg t)
        (sub_nonpos.mpr (not_lt.mp (by simpa [S_neg] using hnot)))
    linarith
  rw [hdecomp]
  rw [Finset.sum_insert htStar_not_mem] at hle
  linarith

/-- Global convergence of the softmax-weighted utility along `softmaxGradIter` to
`optimalUtility Y x` for every temperature `0 < τ`, learning rate `0 < η`, and initialization
`z₀`. -/
theorem tendsto_simplexUtility_softmaxGradIter {τ η : ℝ} (hτ : 0 < τ) (hη : 0 < η)
    (Y : X → T → ℝ) (x : X) (z₀ : T → ℝ) :
    Tendsto (fun k ↦ simplexUtility (Y x) (tempSoftmax τ (softmaxGradIter τ η (Y x) z₀ k)))
      atTop (nhds (optimalUtility Y x)) := by
  classical
  set z : ℕ → T → ℝ := softmaxGradIter τ η (Y x) z₀
  set p : ℕ → StdSimplex ℝ T := fun k ↦ tempSoftmax τ (z k)
  set a : ℕ → ℝ := fun k ↦ simplexUtility (Y x) (p k)
  set u : ℕ → T → ℝ := fun k t ↦ (p k).weights t * (Y x t - a k)
  have ha_mono : Monotone a := monotone_simplexUtility_softmaxGradIter hτ hη (Y x) z₀
  have ha_bdd : BddAbove (Set.range a) :=
    ⟨optimalUtility Y x, by rintro _ ⟨k, rfl⟩; exact simplexUtility_le_optimalUtility Y x (p k)⟩
  set Φ_lim : ℝ := ⨆ k, a k
  have ha_tendsto : Tendsto a atTop (nhds Φ_lim) := tendsto_atTop_ciSup ha_mono ha_bdd
  have ha_le_lim : ∀ k, a k ≤ Φ_lim := fun k ↦ le_ciSup ha_bdd k
  have hlim_le_opt : Φ_lim ≤ optimalUtility Y x :=
    ciSup_le fun k ↦ simplexUtility_le_optimalUtility Y x (p k)
  suffices h_eq : Φ_lim = optimalUtility Y x by rwa [← h_eq]
  by_contra hne
  have h_lt : Φ_lim < optimalUtility Y x := lt_of_le_of_ne hlim_le_opt hne
  obtain ⟨tStar, hopt⟩ := exists_isOptimalTreatment Y x
  have htStar_gt : Φ_lim < Y x tStar :=
    h_lt.trans_eq (isOptimalTreatment_iff_eq_optimalUtility.mp hopt).symm
  have ha_succ : Tendsto (fun k ↦ a (k + 1) - a k) atTop (nhds 0) := by
    simpa [sub_self] using ((tendsto_add_atTop_iff_nat 1).mpr ha_tendsto).sub ha_tendsto
  set κ : ℝ := (η / τ ^ 2) * Real.exp (-(2 * (η / τ ^ 2) * (2 * maxAbsUtility (Y x))))
  have hκ_pos : 0 < κ := mul_pos (div_pos hη (sq_pos_of_pos hτ)) (Real.exp_pos _)
  have hu_tendsto : ∀ t : T, Tendsto (fun k ↦ u k t) atTop (nhds 0) := fun t ↦ by
    have hsq_le : ∀ k, κ * (u k t) ^ 2 ≤ a (k + 1) - a k := fun k ↦ by
      have hstep := simplexUtility_softmaxGradStep_sub_ge hτ hη (Y x) (z k)
      have hmul := mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun s _ ↦ sq_nonneg (u k s)) (Finset.mem_univ t)) hκ_pos.le
      dsimp [a, p, z] at hstep ⊢
      rw [softmaxGradIter_succ]; exact hmul.trans hstep
    have hκsq : Tendsto (fun k ↦ κ * (u k t) ^ 2) atTop (nhds 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ha_succ
        (fun _ ↦ mul_nonneg hκ_pos.le (sq_nonneg _)) hsq_le
    have hsq : Tendsto (fun k ↦ (u k t) ^ 2) atTop (nhds 0) := by
      simpa [hκ_pos.ne'] using hκsq.const_mul κ⁻¹
    have habs : Tendsto (fun k ↦ |u k t|) atTop (nhds 0) := by
      simpa [Function.comp_def, Real.sqrt_sq_eq_abs] using
        (Real.continuous_sqrt.tendsto 0).comp hsq
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using habs)
  have hp_tendsto_zero : ∀ t : T, Y x t ≠ Φ_lim →
      Tendsto (fun k ↦ (p k).weights t) atTop (nhds 0) := fun t ht ↦ by
    have hdiff : Tendsto (fun k ↦ Y x t - a k) atTop (nhds (Y x t - Φ_lim)) :=
      (tendsto_const_nhds (x := Y x t)).sub ha_tendsto
    have hdiv : Tendsto (fun k ↦ u k t * (Y x t - a k)⁻¹) atTop (nhds 0) := by
      simpa using (hu_tendsto t).mul (hdiff.inv₀ (sub_ne_zero.mpr ht))
    refine hdiv.congr' ?_
    filter_upwards [hdiff.eventually_ne (sub_ne_zero.mpr ht)] with k hk
    exact mul_inv_cancel_right₀ hk ((p k).weights t)
  set S₀ : Finset T := Finset.univ.filter (fun s ↦ Y x s = Φ_lim)
  have hS₀_sum : Tendsto (fun k ↦ ∑ s ∈ S₀, (p k).weights s) atTop (nhds 1) := by
    have hnot : Tendsto
        (fun k ↦ ∑ s ∈ Finset.univ.filter (fun s ↦ ¬ Y x s = Φ_lim), (p k).weights s)
        atTop (nhds 0) := by
      simpa using tendsto_sum_finset (Finset.univ.filter (fun s : T ↦ ¬ Y x s = Φ_lim))
        fun s hs ↦ hp_tendsto_zero s (Finset.mem_filter.mp hs).2
    have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub hnot
    rw [sub_zero] at hsub
    refine hsub.congr fun k ↦ ?_
    have hadd := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset T)
      (fun s ↦ Y x s = Φ_lim) (fun s ↦ (p k).weights s)
    linarith [(p k).total_of_fintype]
  set S_neg : Finset T := {s : T | Y x s < Φ_lim}.toFinite.toFinset
  have hev_neg : ∀ᶠ k in atTop, ∀ s ∈ S_neg, Y x s < a k := by
    rw [Finset.eventually_all]
    exact fun s hs ↦ (tendsto_order.mp ha_tendsto).1 (Y x s) (by simpa [S_neg] using hs)
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hev_neg
  have hz_neg_le : ∀ k ≥ K, ∀ s ∈ S_neg, z k s ≤ z K s := by
    intro k hk s hs
    induction k, hk using Nat.le_induction with
    | base => exact le_rfl
    | succ k hKk ih =>
      have hstep : z (k + 1) s = z k s + η * (τ⁻¹ * (p k).weights s * (Y x s - a k)) := by
        dsimp [z, p, a]
        rw [softmaxGradIter_succ, softmaxGradStep_apply, softmaxUtilityGrad_apply]
      have hpos : 0 < η * (τ⁻¹ * (p k).weights s) :=
        mul_pos hη (mul_pos (inv_pos.mpr hτ) (tempSoftmax_pos τ (z k) s))
      have hle : z (k + 1) s ≤ z k s := by
        rw [hstep, ← mul_assoc]; nlinarith [sub_neg.mpr (hK k hKk s hs)]
      exact hle.trans ih
  set γ : ℝ := η * τ⁻¹ * (Y x tStar - Φ_lim)
  have hγ_pos : 0 < γ := mul_pos (mul_pos hη (inv_pos.mpr hτ)) (sub_pos.mpr htStar_gt)
  have hz_tStar_step : ∀ k, γ * (p k).weights tStar ≤ z (k + 1) tStar - z k tStar := fun k ↦ by
    have hstep : z (k + 1) tStar - z k tStar =
        η * τ⁻¹ * (p k).weights tStar * (Y x tStar - a k) := by
      dsimp [z, p, a]
      rw [softmaxGradIter_succ, softmaxGradStep_apply, softmaxUtilityGrad_apply]; ring
    rw [hstep]
    have hpos : 0 ≤ η * τ⁻¹ * (p k).weights tStar :=
      mul_nonneg (mul_nonneg hη.le (inv_pos.mpr hτ).le) ((p k).weights_nonneg tStar)
    calc
      γ * (p k).weights tStar = η * τ⁻¹ * (p k).weights tStar * (Y x tStar - Φ_lim) := by
        dsimp [γ]; ring
      _ ≤ η * τ⁻¹ * (p k).weights tStar * (Y x tStar - a k) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_left (ha_le_lim k) _) hpos
  have hz_tStar_mono : Monotone (fun k ↦ z k tStar) := monotone_nat_of_le_succ fun k ↦ by
    linarith [hz_tStar_step k, mul_nonneg hγ_pos.le ((p k).weights_nonneg tStar)]
  by_cases hbdd : BddAbove (Set.range (fun k ↦ z k tStar))
  · obtain ⟨M_z, hM_z⟩ := hbdd
    have hsum_p_tStar : ∀ k ≥ K,
        γ * (∑ j ∈ Finset.Ico K k, (p j).weights tStar) ≤ M_z - z K tStar := by
      intro k hk
      have htele : γ * (∑ j ∈ Finset.Ico K k, (p j).weights tStar) ≤ z k tStar - z K tStar := by
        induction k, hk using Nat.le_induction with
        | base => simp
        | succ k hKk ih => rw [Finset.sum_Ico_succ_top hKk, mul_add]; linarith [hz_tStar_step k]
      linarith [hM_z ⟨k, rfl⟩]
    set C_neg : ℝ := ∑ s ∈ S_neg, Real.exp ((z K s - z K tStar) / τ) * (Φ_lim - Y x s)
    have hC_neg_nonneg : 0 ≤ C_neg := Finset.sum_nonneg fun s hs ↦
      mul_nonneg (Real.exp_pos _).le
        (sub_nonneg.mpr ((by simpa [S_neg] using hs : Y x s < Φ_lim).le))
    have hgap_bound : ∀ j ≥ K, Φ_lim - a j ≤ C_neg * (p j).weights tStar := by
      intro j hj
      have h1 := gap_le_sum_neg_sub_optimal (p j) htStar_gt
      have h2 : 0 ≤ (p j).weights tStar * (Y x tStar - Φ_lim) :=
        mul_nonneg ((p j).weights_nonneg tStar) (sub_pos.mpr htStar_gt).le
      have h3 : ∑ s ∈ S_neg, (p j).weights s * (Φ_lim - Y x s) ≤
          C_neg * (p j).weights tStar := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun s hs ↦ ?_
        rw [tempSoftmax_weights_eq_mul_exp (z j) s tStar]
        have hexp_le : Real.exp ((z j s - z j tStar) / τ) ≤
            Real.exp ((z K s - z K tStar) / τ) := by
          rw [Real.exp_le_exp, div_le_div_iff_of_pos_right hτ]
          linarith [hz_neg_le j hj s hs, hz_tStar_mono hj]
        have hs_lt : Y x s < Φ_lim := by simpa [S_neg] using hs
        have hpos : 0 ≤ (p j).weights tStar * (Φ_lim - Y x s) :=
          mul_nonneg ((p j).weights_nonneg tStar) (sub_nonneg.mpr hs_lt.le)
        have hmul := mul_le_mul_of_nonneg_right hexp_le hpos
        linarith
      linarith
    have hp_S₀_zero : ∀ s₀ ∈ S₀, Tendsto (fun k ↦ (p k).weights s₀) atTop (nhds 0) := by
      intro s₀ hs₀
      have hs₀_eq : Y x s₀ = Φ_lim := (Finset.mem_filter.mp hs₀).2
      set M_sum : ℝ := max 0 ((M_z - z K tStar) / γ)
      set Z_s₀ : ℝ := z K s₀ + η * τ⁻¹ * C_neg * M_sum
      have hz_s₀_le : ∀ k ≥ K, z k s₀ ≤ Z_s₀ := by
        intro k hk
        have hstep_sum : z k s₀ - z K s₀ ≤
            (η * τ⁻¹ * C_neg) * ∑ j ∈ Finset.Ico K k, (p j).weights tStar := by
          induction k, hk using Nat.le_induction with
          | base => simp
          | succ k hKk ih =>
            rw [Finset.sum_Ico_succ_top hKk, mul_add]
            have hstep : z (k + 1) s₀ - z k s₀ =
                η * τ⁻¹ * (p k).weights s₀ * (Φ_lim - a k) := by
              dsimp [z, p, a]
              rw [softmaxGradIter_succ, softmaxGradStep_apply, softmaxUtilityGrad_apply, hs₀_eq]
              ring
            have hητ : 0 ≤ η * τ⁻¹ := mul_nonneg hη.le (inv_pos.mpr hτ).le
            have hle1 : η * τ⁻¹ * (p k).weights s₀ * (Φ_lim - a k) ≤
                η * τ⁻¹ * (C_neg * (p k).weights tStar) :=
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left ((p k).weights_apply_le_one s₀) hητ)
                (sub_nonneg.mpr (ha_le_lim k))).trans
                (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (hgap_bound k hKk) hητ)
            linarith
        have hsum_le : ∑ j ∈ Finset.Ico K k, (p j).weights tStar ≤ M_sum :=
          ((le_div_iff₀ hγ_pos).mpr (by linarith [hsum_p_tStar k hk])).trans (le_max_right _ _)
        have hmul := mul_le_mul_of_nonneg_left hsum_le
          (mul_nonneg (mul_nonneg hη.le (inv_pos.mpr hτ).le) hC_neg_nonneg)
        dsimp [Z_s₀]; linarith
      have hub : Tendsto
          (fun k ↦ (p k).weights tStar * Real.exp ((Z_s₀ - z K tStar) / τ))
          atTop (nhds 0) := by
        simpa using (hp_tendsto_zero tStar htStar_gt.ne').mul_const
          (Real.exp ((Z_s₀ - z K tStar) / τ))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub
        (Eventually.of_forall fun k ↦ (p k).weights_nonneg s₀) ?_
      filter_upwards [eventually_ge_atTop K] with k hk
      rw [tempSoftmax_weights_eq_mul_exp (z k) s₀ tStar]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) ((p k).weights_nonneg tStar)
      rw [div_le_div_iff_of_pos_right hτ]; linarith [hz_s₀_le k hk, hz_tStar_mono hk]
    have hS₀_zero : Tendsto (fun k ↦ ∑ s₀ ∈ S₀, (p k).weights s₀) atTop (nhds 0) := by
      simpa using tendsto_sum_finset S₀ hp_S₀_zero
    have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique hS₀_sum hS₀_zero
    norm_num at h10
  · set A : ℝ := ∑ s ∈ S_neg, Real.exp (z K s / τ) * (Φ_lim - Y x s)
    have hA_nonneg : 0 ≤ A := Finset.sum_nonneg fun s hs ↦
      mul_nonneg (Real.exp_pos _).le
        (sub_nonneg.mpr ((by simpa [S_neg] using hs : Y x s < Φ_lim).le))
    set B_star : ℝ := τ * Real.log ((A + 1) / (Y x tStar - Φ_lim))
    have hnot_ub : B_star ∉ upperBounds (Set.range (fun k ↦ z k tStar)) :=
      fun hub ↦ hbdd ⟨B_star, hub⟩
    rw [mem_upperBounds] at hnot_ub; push Not at hnot_ub
    obtain ⟨_, ⟨k₀, rfl⟩, hk₀⟩ := hnot_ub
    set k : ℕ := max K k₀
    have hkK : K ≤ k := le_max_left K k₀
    have hzk : B_star < z k tStar := hk₀.trans_le (hz_tStar_mono (le_max_right K k₀))
    have hexp_gt : (A + 1) / (Y x tStar - Φ_lim) < Real.exp (z k tStar / τ) := by
      rw [← Real.exp_log (div_pos (by linarith) (sub_pos.mpr htStar_gt)), Real.exp_lt_exp,
        lt_div_iff₀ hτ]
      linarith
    have hexp_neg_lt : Real.exp (-(z k tStar / τ)) * A < Y x tStar - Φ_lim := by
      rw [Real.exp_neg]
      have hA1 : 0 < A + 1 := by linarith
      have hgap_pos : 0 < Y x tStar - Φ_lim := sub_pos.mpr htStar_gt
      have hinv_lt : (Real.exp (z k tStar / τ))⁻¹ < (Y x tStar - Φ_lim) / (A + 1) := by
        rwa [inv_lt_comm₀ (Real.exp_pos _) (div_pos hgap_pos hA1), inv_div]
      calc
        (Real.exp (z k tStar / τ))⁻¹ * A ≤ ((Y x tStar - Φ_lim) / (A + 1)) * A :=
          mul_le_mul_of_nonneg_right hinv_lt.le hA_nonneg
        _ < ((Y x tStar - Φ_lim) / (A + 1)) * (A + 1) :=
          mul_lt_mul_of_pos_left (by linarith) (div_pos hgap_pos hA1)
        _ = Y x tStar - Φ_lim := div_mul_cancel₀ _ hA1.ne'
    have hle_A : ∑ s ∈ S_neg, (p k).weights s * (Φ_lim - Y x s) ≤
        (p k).weights tStar * (Real.exp (-(z k tStar / τ)) * A) := by
      dsimp [A]; rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun s hs ↦ ?_
      rw [tempSoftmax_weights_eq_mul_exp (z k) s tStar]
      have hexp_le : Real.exp ((z k s - z k tStar) / τ) ≤
          Real.exp (-(z k tStar / τ)) * Real.exp (z K s / τ) := by
        rw [← Real.exp_add, Real.exp_le_exp, sub_div]
        linarith [div_le_div_of_nonneg_right (hz_neg_le k hkK s hs) hτ.le]
      have hs_lt : Y x s < Φ_lim := by simpa [S_neg] using hs
      have hpos : 0 ≤ (p k).weights tStar * (Φ_lim - Y x s) :=
        mul_nonneg ((p k).weights_nonneg tStar) (sub_nonneg.mpr hs_lt.le)
      linarith [mul_le_mul_of_nonneg_right hexp_le hpos]
    have hsum_lt := hle_A.trans_lt
      (mul_lt_mul_of_pos_left hexp_neg_lt (tempSoftmax_pos τ (z k) tStar))
    linarith [gap_le_sum_neg_sub_optimal (p k) htStar_gt, sub_nonneg.mpr (ha_le_lim k)]

/-! ### Simplex mass concentration and multi-sample surrogate regret convergence -/

/-- Any sequence of simplex distributions whose expected utility converges to `optimalUtility Y x`
assigns vanishing probability mass to every suboptimal treatment. -/
theorem tendsto_weights_zero_of_tendsto_optimalUtility {Y : X → T → ℝ} {x : X}
    {p : ℕ → StdSimplex ℝ T}
    (hp : Tendsto (fun k ↦ simplexUtility (Y x) (p k)) atTop (nhds (optimalUtility Y x)))
    {t : T} (ht : ¬ IsOptimalTreatment Y x t) :
    Tendsto (fun k ↦ (p k).weights t) atTop (nhds 0) := by
  have hlt : Y x t < optimalUtility Y x :=
    lt_of_le_of_ne (le_optimalUtility Y x t) (mt isOptimalTreatment_iff_eq_optimalUtility.mpr ht)
  set Δ : ℝ := optimalUtility Y x - Y x t
  have hΔ_pos : 0 < Δ := sub_pos.mpr hlt
  have hbound : ∀ k, Δ * (p k).weights t ≤ optimalUtility Y x - simplexUtility (Y x) (p k) := by
    intro k
    have hdecomp : optimalUtility Y x - simplexUtility (Y x) (p k) =
        ∑ s : T, (p k).weights s * (optimalUtility Y x - Y x s) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, (p k).total_of_fintype, one_mul,
        simplexUtility_apply]
    rw [hdecomp, mul_comm]
    exact Finset.single_le_sum
      (fun s _ ↦ mul_nonneg ((p k).weights_nonneg s) (sub_nonneg.mpr (le_optimalUtility Y x s)))
      (Finset.mem_univ t)
  have hgap : Tendsto (fun k ↦ optimalUtility Y x - simplexUtility (Y x) (p k))
      atTop (nhds 0) := by
    have h := (tendsto_const_nhds (x := optimalUtility Y x)).sub hp
    rwa [sub_self] at h
  have hΔp : Tendsto (fun k ↦ Δ * (p k).weights t) atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgap
      (fun k ↦ mul_nonneg hΔ_pos.le ((p k).weights_nonneg t)) hbound
  simpa [hΔ_pos.ne'] using hΔp.const_mul Δ⁻¹

/-- Under a uniquely optimal treatment `tStar`, expected utility along a sequence of simplex
distributions `p k` converges to `Y x tStar` if and only if `(p k).weights` converges
coordinatewise to the one-hot point mass `(StdSimplex.single tStar).weights`. -/
theorem tendsto_simplexUtility_optimal_iff_tendsto_weights {Y : X → T → ℝ}
    {x : X} {tStar : T} (huniq : IsUniqueOptimalTreatment Y x tStar)
    (p : ℕ → StdSimplex ℝ T) :
    Tendsto (fun k ↦ simplexUtility (Y x) (p k)) atTop (nhds (Y x tStar)) ↔
      ∀ t : T,
        Tendsto (fun k ↦ (p k).weights t) atTop
          (nhds ((StdSimplex.single (R := ℝ) tStar).weights t)) := by
  classical
  have htStar_opt : Y x tStar = optimalUtility Y x :=
    isOptimalTreatment_iff_eq_optimalUtility.mp huniq.isOptimalTreatment
  refine ⟨fun hp t ↦ ?_, fun hp ↦ ?_⟩
  · rw [htStar_opt] at hp
    by_cases ht : t = tStar
    · subst ht
      simp only [StdSimplex.weights_single, Finsupp.single_eq_same]
      have herase : Tendsto
          (fun k ↦ ∑ s ∈ Finset.univ.erase t, (p k).weights s) atTop (nhds 0) := by
        simpa using tendsto_sum_finset (Finset.univ.erase t) fun s hs ↦
          tendsto_weights_zero_of_tendsto_optimalUtility hp fun hopt_s ↦
            (Finset.ne_of_mem_erase hs) (huniq.eq_of_isOptimalTreatment hopt_s)
      have htot : ∀ k, (p k).weights t = 1 - ∑ s ∈ Finset.univ.erase t, (p k).weights s := by
        intro k
        have h := (p k).total_of_fintype
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t)] at h
        linarith
      have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub herase
      rw [sub_zero] at hsub
      exact hsub.congr fun k ↦ (htot k).symm
    · rw [StdSimplex.weights_single, Finsupp.single_eq_of_ne ht]
      exact tendsto_weights_zero_of_tendsto_optimalUtility hp fun hopt_t ↦
        ht (huniq.eq_of_isOptimalTreatment hopt_t)
  · simp_rw [simplexUtility_apply]
    have hsum := tendsto_sum_finset (Finset.univ : Finset T) fun t _ ↦
      (hp t).mul_const (Y x t)
    have hlim : (∑ t : T, (StdSimplex.single (R := ℝ) tStar).weights t * Y x t) = Y x tStar := by
      simpa [simplexUtility_apply] using simplexUtility_single (Y x) tStar
    rwa [hlim] at hsum

/-- Single-instance softmax surrogate regret converges to `0` along `softmaxGradIter` for every
`0 < τ`, `0 < η`, and initial logits `z₀`. -/
theorem tendsto_instanceSoftmaxRegret_softmaxGradIter {τ η : ℝ} (hτ : 0 < τ) (hη : 0 < η)
    (Y : X → T → ℝ) (x : X) (z₀ : T → ℝ) :
    Tendsto (fun k ↦ instanceSoftmaxRegret τ Y x (softmaxGradIter τ η (Y x) z₀ k))
      atTop (nhds 0) := by
  simp_rw [instanceSoftmaxRegret_apply]
  have h := (tendsto_const_nhds (x := optimalUtility Y x)).sub
    (tendsto_simplexUtility_softmaxGradIter hτ hη Y x z₀)
  rwa [sub_self] at h

/-- Along `softmaxGradIter`, the softmax weight of every suboptimal treatment converges to `0`. -/
theorem tendsto_tempSoftmax_softmaxGradIter_of_not_isOptimalTreatment {τ η : ℝ} (hτ : 0 < τ)
    (hη : 0 < η) (Y : X → T → ℝ) (x : X) (z₀ : T → ℝ) {t : T}
    (ht : ¬ IsOptimalTreatment Y x t) :
    Tendsto (fun k ↦ (tempSoftmax τ (softmaxGradIter τ η (Y x) z₀ k)).weights t)
      atTop (nhds 0) :=
  tendsto_weights_zero_of_tendsto_optimalUtility
    (tendsto_simplexUtility_softmaxGradIter hτ hη Y x z₀) ht

/-- Along `softmaxGradIter`, total softmax probability mass on the set of optimal treatments
converges to `1` even when multiple treatments tie for the maximum utility. -/
theorem tendsto_sum_optimal_tempSoftmax_softmaxGradIter {τ η : ℝ} (hτ : 0 < τ) (hη : 0 < η)
    (Y : X → T → ℝ) (x : X) (z₀ : T → ℝ) :
    Tendsto
      (fun k ↦ ∑ t ∈ ({t : T | IsOptimalTreatment Y x t}.toFinite.toFinset),
        (tempSoftmax τ (softmaxGradIter τ η (Y x) z₀ k)).weights t)
      atTop (nhds 1) := by
  classical
  have hnot : Tendsto
      (fun k ↦ ∑ t ∈ Finset.univ.filter (fun t ↦ ¬ IsOptimalTreatment Y x t),
        (tempSoftmax τ (softmaxGradIter τ η (Y x) z₀ k)).weights t)
      atTop (nhds 0) := by
    simpa using tendsto_sum_finset
      (Finset.univ.filter (fun t : T ↦ ¬ IsOptimalTreatment Y x t)) fun t ht ↦
        tendsto_tempSoftmax_softmaxGradIter_of_not_isOptimalTreatment hτ hη Y x z₀
          (Finset.mem_filter.mp ht).2
  have hfilt : ({t : T | IsOptimalTreatment Y x t}.toFinite.toFinset) =
      Finset.univ.filter (IsOptimalTreatment Y x) := by
    ext t
    simp
  have htot : ∀ k,
      (∑ t ∈ ({t : T | IsOptimalTreatment Y x t}.toFinite.toFinset),
        (tempSoftmax τ (softmaxGradIter τ η (Y x) z₀ k)).weights t) =
      1 - ∑ t ∈ Finset.univ.filter (fun t ↦ ¬ IsOptimalTreatment Y x t),
        (tempSoftmax τ (softmaxGradIter τ η (Y x) z₀ k)).weights t := by
    intro k
    rw [hfilt]
    have hadd := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset T)
      (IsOptimalTreatment Y x)
      (fun t ↦ (tempSoftmax τ (softmaxGradIter τ η (Y x) z₀ k)).weights t)
    linarith [(tempSoftmax τ (softmaxGradIter τ η (Y x) z₀ k)).total_of_fintype]
  have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub hnot
  rw [sub_zero] at hsub
  exact hsub.congr fun k ↦ (htot k).symm

/-- Under `IsUniqueOptimalTreatment Y x tStar`, single-query gradient descent `softmaxGradIter`
concentrates all softmax probability mass on the one-hot point mass `StdSimplex.single tStar`. -/
theorem tendsto_tempSoftmax_softmaxGradIter {τ η : ℝ} (hτ : 0 < τ) (hη : 0 < η)
    (Y : X → T → ℝ) (x : X) (z₀ : T → ℝ) {tStar : T} (huniq : IsUniqueOptimalTreatment Y x tStar)
    (t : T) :
    Tendsto (fun k ↦ (tempSoftmax τ (softmaxGradIter τ η (Y x) z₀ k)).weights t)
      atTop (nhds ((StdSimplex.single (R := ℝ) tStar).weights t)) := by
  refine (tendsto_simplexUtility_optimal_iff_tendsto_weights huniq _).mp ?_ t
  rw [isOptimalTreatment_iff_eq_optimalUtility.mp huniq.isOptimalTreatment]
  exact tendsto_simplexUtility_softmaxGradIter hτ hη Y x z₀

/-- Multi-sample empirical `softmaxSurrogateRegret` converges to `0` under gradient descent
`empiricalSoftmaxGradIter` for every `0 < τ`, `0 < η`, `0 < n`, sample `x : Fin n → X`, utility
`Y`, and initial tabular policy `f₀`. -/
theorem tendsto_softmaxSurrogateRegret_empiricalSoftmaxGradIter {τ η : ℝ} (hτ : 0 < τ)
    (hη : 0 < η) {n : ℕ} (hn : 0 < n) (x : Fin n → X) (Y f₀ : X → T → ℝ) :
    Tendsto (fun k ↦ softmaxSurrogateRegret τ x Y (empiricalSoftmaxGradIter τ η x Y f₀ k))
      atTop (nhds 0) := by
  simp_rw [softmaxSurrogateRegret_eq_sum_instanceSoftmaxRegret,
    empiricalSoftmaxGradIter_eq_softmaxGradIter]
  have hterm : ∀ i : Fin n,
      Tendsto
        (fun k ↦ instanceSoftmaxRegret τ Y (x i)
          (softmaxGradIter τ
            (η * (({j : Fin n | x j = x i}.toFinite.toFinset).card : ℝ) / n)
            (Y (x i)) (f₀ (x i)) k))
        atTop (nhds 0) := by
    intro i
    have hcard_pos : 0 < (({j : Fin n | x j = x i}.toFinite.toFinset).card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i, by simp⟩)
    have hη_eff : 0 < η * (({j : Fin n | x j = x i}.toFinite.toFinset).card : ℝ) / n :=
      div_pos (mul_pos hη hcard_pos) (Nat.cast_pos.mpr hn)
    exact tendsto_instanceSoftmaxRegret_softmaxGradIter hτ hη_eff Y (x i) (f₀ (x i))
  have hsum : Tendsto
      (fun k ↦ ∑ i : Fin n, instanceSoftmaxRegret τ Y (x i)
        (softmaxGradIter τ
          (η * (({j : Fin n | x j = x i}.toFinite.toFinset).card : ℝ) / n)
          (Y (x i)) (f₀ (x i)) k))
      atTop (nhds 0) := by
    simpa using tendsto_sum_finset (Finset.univ : Finset (Fin n)) fun i _ ↦ hterm i
  simpa using hsum.const_mul (n : ℝ)⁻¹

/-- Under uniquely optimal treatments `tStar i` at each sample query `x i`, optimizing
`softmaxSurrogateRegret` by gradient descent (`empiricalSoftmaxGradIter`) concentrates all softmax
probability mass at `x i` onto the one-hot point mass `StdSimplex.single (tStar i)`. -/
theorem proposition_2_softmax_concentration {τ η : ℝ} (hτ : 0 < τ) (hη : 0 < η)
    {n : ℕ} (x : Fin n → X) (Y f₀ : X → T → ℝ) {tStar : Fin n → T}
    (htStar : ∀ i, IsUniqueOptimalTreatment Y (x i) (tStar i)) (i : Fin n) (t : T) :
    Tendsto
      (fun k ↦ (tempSoftmax τ (empiricalSoftmaxGradIter τ η x Y f₀ k (x i))).weights t)
      atTop (nhds ((StdSimplex.single (R := ℝ) (tStar i)).weights t)) := by
  simp_rw [empiricalSoftmaxGradIter_eq_softmaxGradIter]
  have hcard_pos : 0 < (({j : Fin n | x j = x i}.toFinite.toFinset).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i, by simp⟩)
  have hη_eff : 0 < η * (({j : Fin n | x j = x i}.toFinite.toFinset).card : ℝ) / n :=
    div_pos (mul_pos hη hcard_pos) (Nat.cast_pos.mpr (Fin.pos i))
  exact tendsto_tempSoftmax_softmaxGradIter hτ hη_eff Y (x i) (f₀ (x i)) (htStar i) t

/-- Pointwise `if`-expression form of `proposition_2_softmax_concentration`: softmax weights at
`x i` converge to `1` at `t = tStar i` and `0` otherwise. -/
theorem proposition_2_softmax_concentration_ite [DecidableEq T] {τ η : ℝ} (hτ : 0 < τ) (hη : 0 < η)
    {n : ℕ} (x : Fin n → X) (Y f₀ : X → T → ℝ) {tStar : Fin n → T}
    (htStar : ∀ i, IsUniqueOptimalTreatment Y (x i) (tStar i)) (i : Fin n) (t : T) :
    Tendsto
      (fun k ↦ (tempSoftmax τ (empiricalSoftmaxGradIter τ η x Y f₀ k (x i))).weights t)
      atTop (nhds (if t = tStar i then 1 else 0)) := by
  have h := proposition_2_softmax_concentration hτ hη x Y f₀ htStar i t
  by_cases ht : t = tStar i
  · subst ht
    simpa [StdSimplex.weights_single] using h
  · simpa [ht, StdSimplex.weights_single, Finsupp.single_eq_of_ne ht] using h

/-- Under uniquely optimal treatments `tStar i` at each sample query `x i`, after finitely many
gradient descent steps `tStar i` strictly dominates every other treatment in the pre-softmax
logit scores `empiricalSoftmaxGradIter τ η x Y f₀ k (x i)`. -/
theorem eventually_isUniqueOptimalTreatment_empiricalSoftmaxGradIter {τ η : ℝ} (hτ : 0 < τ)
    (hη : 0 < η) {n : ℕ} (x : Fin n → X) (Y f₀ : X → T → ℝ) {tStar : Fin n → T}
    (htStar : ∀ i, IsUniqueOptimalTreatment Y (x i) (tStar i)) :
    ∀ᶠ k in atTop, ∀ i : Fin n,
      IsUniqueOptimalTreatment (empiricalSoftmaxGradIter τ η x Y f₀ k) (x i) (tStar i) := by
  classical
  rw [eventually_all]
  intro i
  have h_one : ∀ᶠ k in atTop,
      (2⁻¹ : ℝ) <
        (tempSoftmax τ (empiricalSoftmaxGradIter τ η x Y f₀ k (x i))).weights (tStar i) := by
    have h := proposition_2_softmax_concentration_ite hτ hη x Y f₀ htStar i (tStar i)
    simp only [ite_true] at h
    exact (tendsto_order.mp h).1 (2⁻¹ : ℝ) (by norm_num)
  have h_sub : ∀ᶠ k in atTop, ∀ t ∈ Finset.univ.erase (tStar i),
      (tempSoftmax τ (empiricalSoftmaxGradIter τ η x Y f₀ k (x i))).weights t < (2⁻¹ : ℝ) := by
    rw [Finset.eventually_all]
    intro t ht
    have hne : t ≠ tStar i := Finset.ne_of_mem_erase ht
    have h := proposition_2_softmax_concentration_ite hτ hη x Y f₀ htStar i t
    simp only [hne, ite_false] at h
    exact (tendsto_order.mp h).2 (2⁻¹ : ℝ) (by norm_num)
  filter_upwards [h_one, h_sub] with k hk_one hk_sub
  rw [isUniqueOptimalTreatment_iff]
  intro t hne
  rw [← tempSoftmax_lt_iff hτ]
  exact (hk_sub t (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ t⟩)).trans hk_one

/-- Under uniquely optimal treatments `tStar i`, the greedy deterministic policy
`optimalTreatment (empiricalSoftmaxGradIter τ η x Y f₀ k)` eventually selects `tStar i` at every
sample `x i` and achieves exact zero `empiricalRegret`. -/
theorem eventually_optimalTreatment_empiricalSoftmaxGradIter [LinearOrder T] {τ η : ℝ}
    (hτ : 0 < τ) (hη : 0 < η) {n : ℕ} (x : Fin n → X) (Y f₀ : X → T → ℝ) {tStar : Fin n → T}
    (htStar : ∀ i, IsUniqueOptimalTreatment Y (x i) (tStar i)) :
    ∀ᶠ k in atTop,
      (∀ i : Fin n, optimalTreatment (empiricalSoftmaxGradIter τ η x Y f₀ k) (x i) = tStar i) ∧
        empiricalRegret x Y (optimalTreatment (empiricalSoftmaxGradIter τ η x Y f₀ k)) = 0 := by
  filter_upwards [
    eventually_isUniqueOptimalTreatment_empiricalSoftmaxGradIter hτ hη x Y f₀ htStar] with k hk
  have hsel : ∀ i : Fin n,
      optimalTreatment (empiricalSoftmaxGradIter τ η x Y f₀ k) (x i) = tStar i := fun i ↦
    (hk i).eq_of_isOptimalTreatment (isOptimalTreatment_optimalTreatment _ (x i))
  refine ⟨hsel, ?_⟩
  rw [empiricalRegret_def]
  have hzero : (∑ i : Fin n,
      (optimalUtility Y (x i) -
        Y (x i) (optimalTreatment (empiricalSoftmaxGradIter τ η x Y f₀ k) (x i)))) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [hsel i, isOptimalTreatment_iff_eq_optimalUtility.mp (htStar i).isOptimalTreatment,
      sub_self]
  rw [hzero, mul_zero]

end ConvergenceProof

/-! ### Source discrepancy counterexamples: tied optimal treatments and affine network policies -/

section ErrataCounterexamples

/-- Counterexample showing that without uniqueness of the optimal treatment, gradient descent on
`softmaxSurrogateRegret` over `n = 2` distinct queries in `EuclideanSpace ℝ (Fin 1)` and `Fin 3`
with `[0, 1]`-valued utilities `![1, 1, 0]` starts at strictly positive surrogate regret, strictly
increases expected utility at every step `k`, and drives `softmaxSurrogateRegret` to `0`, yet
converges to weights `(1/2, 1/2, 0)` and never concentrates mass on any single treatment. -/
theorem errata_prop2_tied_optimal_not_concentrating :
    let x : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun i ↦ toLp 2 (fun _ : Fin 1 ↦ (i.val : ℝ))
    let Y : EuclideanSpace ℝ (Fin 1) → Fin 3 → ℝ := fun _ ↦ ![1, 1, 0]
    let f₀ : EuclideanSpace ℝ (Fin 1) → Fin 3 → ℝ := fun _ _ ↦ 0
    Function.Injective x ∧
      (∀ q : EuclideanSpace ℝ (Fin 1), ∀ t : Fin 3, 0 ≤ Y q t ∧ Y q t ≤ 1) ∧
      (∀ i : Fin 2, IsOptimalTreatment Y (x i) 0 ∧ IsOptimalTreatment Y (x i) 1 ∧
        ¬ IsOptimalTreatment Y (x i) 2) ∧
      0 < softmaxSurrogateRegret 1 x Y f₀ ∧
      (∀ (i : Fin 2) (k : ℕ),
        simplexUtility (Y (x i)) (tempSoftmax 1 (empiricalSoftmaxGradIter 1 1 x Y f₀ k (x i))) <
          simplexUtility (Y (x i))
            (tempSoftmax 1 (empiricalSoftmaxGradIter 1 1 x Y f₀ (k + 1) (x i)))) ∧
      Tendsto (fun k ↦ softmaxSurrogateRegret 1 x Y (empiricalSoftmaxGradIter 1 1 x Y f₀ k))
        atTop (nhds 0) ∧
      (∀ i : Fin 2,
        Tendsto (fun k ↦ (tempSoftmax 1 (empiricalSoftmaxGradIter 1 1 x Y f₀ k (x i))).weights 0)
          atTop (nhds (2⁻¹ : ℝ)) ∧
        Tendsto (fun k ↦ (tempSoftmax 1 (empiricalSoftmaxGradIter 1 1 x Y f₀ k (x i))).weights 1)
          atTop (nhds (2⁻¹ : ℝ)) ∧
        Tendsto (fun k ↦ (tempSoftmax 1 (empiricalSoftmaxGradIter 1 1 x Y f₀ k (x i))).weights 2)
          atTop (nhds 0)) ∧
      ∀ (i : Fin 2) (tStar : Fin 3),
        ¬ Tendsto
          (fun k ↦ (tempSoftmax 1 (empiricalSoftmaxGradIter 1 1 x Y f₀ k (x i))).weights tStar)
          atTop (nhds 1) := by
  intro x Y f₀
  have hinj : Function.Injective x := fun i j hij ↦ Fin.ext <| by
    simpa [x] using congrFun (congrArg (ofLp : EuclideanSpace ℝ (Fin 1) → Fin 1 → ℝ) hij) 0
  have hopt : ∀ i : Fin 2, IsOptimalTreatment Y (x i) 0 ∧ IsOptimalTreatment Y (x i) 1 ∧
      ¬ IsOptimalTreatment Y (x i) 2 := fun _ ↦
    ⟨isOptimalTreatment_iff.mpr fun t ↦ by fin_cases t <;> norm_num [Y],
     isOptimalTreatment_iff.mpr fun t ↦ by fin_cases t <;> norm_num [Y],
     by rw [isOptimalTreatment_iff]; push Not; exact ⟨0, by norm_num [Y]⟩⟩
  have hpos_init : 0 < softmaxSurrogateRegret 1 x Y f₀ := by
    have hlt : ∀ i : Fin 2, 0 < instanceSoftmaxRegret 1 Y (x i) (f₀ (x i)) := fun i ↦
      sub_pos.mpr ((simplexUtility_tempSoftmax_lt_optimalUtility_iff 1 Y (x i) (f₀ (x i))).mpr
        ⟨0, 2, by norm_num [Y]⟩)
    rw [softmaxSurrogateRegret_eq_sum_instanceSoftmaxRegret, Fin.sum_univ_two]
    linarith [hlt 0, hlt 1]
  have hstrict : ∀ (i : Fin 2) (k : ℕ),
      simplexUtility (Y (x i)) (tempSoftmax 1 (empiricalSoftmaxGradIter 1 1 x Y f₀ k (x i))) <
        simplexUtility (Y (x i))
          (tempSoftmax 1 (empiricalSoftmaxGradIter 1 1 x Y f₀ (k + 1) (x i))) := fun i k ↦ by
    rw [empiricalSoftmaxGradIter_apply_of_injective 1 1 hinj Y f₀ k i,
      empiricalSoftmaxGradIter_apply_of_injective 1 1 hinj Y f₀ (k + 1) i]
    exact simplexUtility_softmaxGradIter_lt_succ_of_ne zero_lt_one (by norm_num) Y (x i)
      (f₀ (x i)) ⟨0, 2, by norm_num [Y]⟩ k
  have hsymm : ∀ (i : Fin 2) (k : ℕ),
      softmaxGradIter 1 (1 / (2 : ℕ)) (Y (x i)) (f₀ (x i)) k 0 =
        softmaxGradIter 1 (1 / (2 : ℕ)) (Y (x i)) (f₀ (x i)) k 1 := by
    intro i k; induction k with
    | zero => rfl
    | succ k ih =>
      simp only [softmaxGradIter_succ, softmaxGradStep_apply, softmaxUtilityGrad_apply,
        tempSoftmax_apply, ih, Y, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hweights : ∀ i : Fin 2,
      Tendsto (fun k ↦ (tempSoftmax 1 (empiricalSoftmaxGradIter 1 1 x Y f₀ k (x i))).weights 0)
        atTop (nhds (2⁻¹ : ℝ)) ∧
      Tendsto (fun k ↦ (tempSoftmax 1 (empiricalSoftmaxGradIter 1 1 x Y f₀ k (x i))).weights 1)
        atTop (nhds (2⁻¹ : ℝ)) ∧
      Tendsto (fun k ↦ (tempSoftmax 1 (empiricalSoftmaxGradIter 1 1 x Y f₀ k (x i))).weights 2)
        atTop (nhds 0) := by
    intro i
    simp_rw [empiricalSoftmaxGradIter_apply_of_injective 1 1 hinj Y f₀ _ i]
    let g := softmaxGradIter 1 (1 / (2 : ℕ)) (Y (x i)) (f₀ (x i))
    have hw2 : Tendsto (fun k ↦ (tempSoftmax 1 (g k)).weights 2) atTop (nhds 0) :=
      tendsto_tempSoftmax_softmaxGradIter_of_not_isOptimalTreatment zero_lt_one (by norm_num) Y
        (x i) (f₀ (x i)) (hopt i).2.2
    have heq01 : ∀ k, (tempSoftmax 1 (g k)).weights 1 = (tempSoftmax 1 (g k)).weights 0 :=
      fun k ↦ by simp only [g, tempSoftmax_apply, hsymm i k]
    have hw0_eq : ∀ k, (tempSoftmax 1 (g k)).weights 0 =
        (1 - (tempSoftmax 1 (g k)).weights 2) / 2 := fun k ↦ by
      have htot := (tempSoftmax 1 (g k)).total_of_fintype
      rw [Fin.sum_univ_three, heq01 k] at htot; linarith
    have hsub := ((tendsto_const_nhds (x := (1 : ℝ))).sub hw2).div_const 2
    have hhalf : ((1 - (0 : ℝ)) / 2 : ℝ) = 2⁻¹ := by norm_num
    rw [hhalf] at hsub
    have hw0 := hsub.congr fun k ↦ (hw0_eq k).symm
    exact ⟨hw0, hw0.congr (fun k ↦ (heq01 k).symm), hw2⟩
  refine ⟨hinj, fun _ t ↦ by fin_cases t <;> simp [Y], hopt, hpos_init, hstrict,
    tendsto_softmaxSurrogateRegret_empiricalSoftmaxGradIter zero_lt_one zero_lt_one (by norm_num)
      x Y f₀, hweights, fun i tStar h_one ↦ ?_⟩
  fin_cases tStar
  · linarith [tendsto_nhds_unique (hweights i).1 h_one]
  · linarith [tendsto_nhds_unique (hweights i).2.1 h_one]
  · linarith [tendsto_nhds_unique (hweights i).2.2 h_one]

/-- Counterexample showing that for affine routing networks
`L_seq : ℕ → (EuclideanSpace ℝ (Fin 1) →ᵃ[ℝ] (Fin 2 → ℝ))` on three distinct queries in
`EuclideanSpace ℝ (Fin 1)` with `[0, 1]`-valued utilities and uniquely optimal treatments
`tStar = ![0, 1, 0]`, no optimization sequence `L_seq` and temperature `0 < τ` can concentrate
softmax probability mass on `tStar i` at all three queries simultaneously. -/
theorem errata_prop2_affine_network_not_concentrating :
    let x : Fin 3 → EuclideanSpace ℝ (Fin 1) :=
      fun i ↦ toLp 2 (fun _ : Fin 1 ↦ (i.val : ℝ) - 1)
    let Y : EuclideanSpace ℝ (Fin 1) → Fin 2 → ℝ :=
      fun q ↦ ![min 1 ((ofLp q 0) ^ 2), (2⁻¹ : ℝ)]
    let tStar : Fin 3 → Fin 2 := ![0, 1, 0]
    Function.Injective x ∧
      (∀ q : EuclideanSpace ℝ (Fin 1), ∀ t : Fin 2, 0 ≤ Y q t ∧ Y q t ≤ 1) ∧
      (∀ i : Fin 3, IsUniqueOptimalTreatment Y (x i) (tStar i)) ∧
      ∀ {τ : ℝ}, 0 < τ →
        ∀ L_seq : ℕ → (EuclideanSpace ℝ (Fin 1) →ᵃ[ℝ] (Fin 2 → ℝ)),
          ¬ ∀ i : Fin 3,
            Tendsto (fun k ↦ (tempSoftmax τ (L_seq k (x i))).weights (tStar i))
              atTop (nhds 1) := by
  intro x Y tStar
  have hinj : Function.Injective x := by
    intro i j hij
    have h0 : ofLp (x i) 0 = ofLp (x j) 0 :=
      congrFun (congrArg (ofLp : EuclideanSpace ℝ (Fin 1) → Fin 1 → ℝ) hij) 0
    dsimp [x] at h0
    have hval : (i.val : ℝ) = (j.val : ℝ) := by linarith
    exact Fin.ext (Nat.cast_injective hval)
  have hY_bounds : ∀ q : EuclideanSpace ℝ (Fin 1), ∀ t : Fin 2, 0 ≤ Y q t ∧ Y q t ≤ 1 := by
    intro q t
    fin_cases t
    · simp only [Y, Fin.zero_eta, Matrix.cons_val_zero]
      exact ⟨le_min zero_le_one (sq_nonneg _), min_le_left _ _⟩
    · simp only [Y, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      norm_num
  have huniq : ∀ i : Fin 3, IsUniqueOptimalTreatment Y (x i) (tStar i) := by
    intro i
    rw [isUniqueOptimalTreatment_iff]
    fin_cases i <;> intro t ht <;> fin_cases t <;>
      simp_all [x, Y, tStar] <;> norm_num
  refine ⟨hinj, hY_bounds, huniq, fun {τ} hτ L_seq hall ↦ ?_⟩
  have h_logit_gt : ∀ {z : Fin 2 → ℝ} {s r : Fin 2}, s ≠ r →
      (2⁻¹ : ℝ) < (tempSoftmax τ z).weights s → z r < z s := by
    intro z s r hne hs
    have htot := (tempSoftmax τ z).total_of_fintype
    rw [Fin.sum_univ_two] at htot
    have hlt : (tempSoftmax τ z).weights r < (tempSoftmax τ z).weights s := by
      fin_cases s <;> fin_cases r <;> simp_all <;> linarith
    exact (tempSoftmax_lt_iff hτ z r s).mp hlt
  have hev0 : ∀ᶠ k in atTop, (2⁻¹ : ℝ) < (tempSoftmax τ (L_seq k (x 0))).weights 0 :=
    (tendsto_order.mp (hall 0)).1 (2⁻¹ : ℝ) (by norm_num)
  have hev1 : ∀ᶠ k in atTop, (2⁻¹ : ℝ) < (tempSoftmax τ (L_seq k (x 1))).weights 1 :=
    (tendsto_order.mp (hall 1)).1 (2⁻¹ : ℝ) (by norm_num)
  have hev2 : ∀ᶠ k in atTop, (2⁻¹ : ℝ) < (tempSoftmax τ (L_seq k (x 2))).weights 0 :=
    (tendsto_order.mp (hall 2)).1 (2⁻¹ : ℝ) (by norm_num)
  obtain ⟨k, hk0, hk1, hk2⟩ := (hev0.and (hev1.and hev2)).exists
  have hl0 : L_seq k (x 0) 1 < L_seq k (x 0) 0 := h_logit_gt (by decide) hk0
  have hl1 : L_seq k (x 1) 0 < L_seq k (x 1) 1 := h_logit_gt (by decide) hk1
  have hl2 : L_seq k (x 2) 1 < L_seq k (x 2) 0 := h_logit_gt (by decide) hk2
  have hmid : x 1 = AffineMap.lineMap (x 0) (x 2) (2⁻¹ : ℝ) := by
    ext j
    fin_cases j
    simp [x, AffineMap.lineMap_apply_module]
    norm_num
  have haff : L_seq k (x 1) = AffineMap.lineMap (L_seq k (x 0)) (L_seq k (x 2)) (2⁻¹ : ℝ) := by
    rw [hmid]
    exact (L_seq k).apply_lineMap (x 0) (x 2) (2⁻¹ : ℝ)
  have haff0 :
      L_seq k (x 1) 0 = (1 - (2⁻¹ : ℝ)) * L_seq k (x 0) 0 + (2⁻¹ : ℝ) * L_seq k (x 2) 0 := by
    simpa [AffineMap.lineMap_apply_module] using congrFun haff 0
  have haff1 :
      L_seq k (x 1) 1 = (1 - (2⁻¹ : ℝ)) * L_seq k (x 0) 1 + (2⁻¹ : ℝ) * L_seq k (x 2) 1 := by
    simpa [AffineMap.lineMap_apply_module] using congrFun haff 1
  linarith

end ErrataCounterexamples

end Papers.arxiv_2505_16037
