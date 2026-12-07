module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yann Ollivier, "Which Features are Best for
   Successor Features?", arXiv:2502.10790 (v1), https://arxiv.org/abs/2502.10790. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_10790.L2RhoAndLaplacian
public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Boltzmann Policies, Regularized Return, and Softmax Taylor Bounds

Section 2.2 and Section 6 (`L1125-1195`) of Yann Ollivier, *Which Features are Best for Successor
Features?* (`arXiv:2502.10790v1`): Boltzmann policies $\mathrm{Bolt}_{\pi_0}(f)$ at temperature
$T$, KL-regularized reward and return $G^\pi_r$, the Gibbs variational principle, and global
non-asymptotic Taylor remainder bounds and $O(1 / T^2)$ asymptotics for Boltzmann policies and KL
penalties under standard Lean axioms.

## Source correspondence

Corresponds to `whylowfreq.tex`, Section 2.2 (`L394-515`) and
Section 6 (`L1125-1195`).

## Formalization Notes

None.
-/

public section

open Asymptotics Filter Finset InformationTheory Matrix ProbabilityTheory Topology
open scoped BigOperators

namespace Papers.arxiv_2502_10790

section BoltzmannPolicy

variable {S A : Type*} [Fintype A]

/-- Partition function $Z_s = \sum_a \pi_0(a \mid s) \exp(f(s, a) / T)$ of
$\mathrm{Bolt}_{\pi_0}$. -/
noncomputable def boltzmannPartition (π₀ : Matrix S A ℝ) (T : ℝ) (f : S × A → ℝ) (s : S) : ℝ :=
  ∑ a : A, π₀ s a * Real.exp (f (s, a) / T)

/-- Definitional formula for `boltzmannPartition`. -/
lemma boltzmannPartition_def (π₀ : Matrix S A ℝ) (T : ℝ) (f : S × A → ℝ) :
    boltzmannPartition π₀ T f = fun s ↦ ∑ a : A, π₀ s a * Real.exp (f (s, a) / T) := (rfl)

/-- Pointwise evaluation of `boltzmannPartition`. -/
@[simp, grind =]
lemma boltzmannPartition_apply (π₀ : Matrix S A ℝ) (T : ℝ) (f : S × A → ℝ) (s : S) :
    boltzmannPartition π₀ T f s = ∑ a : A, π₀ s a * Real.exp (f (s, a) / T) := (rfl)

/-- Boltzmann policy $\mathrm{Bolt}_{\pi_0}(f)(s, a) \propto \pi_0(s, a) \exp(f(s, a) / T)$. -/
noncomputable def boltzmannPolicy (π₀ : Matrix S A ℝ) (T : ℝ) (f : S × A → ℝ) : Matrix S A ℝ :=
  Matrix.of fun s a ↦ π₀ s a * Real.exp (f (s, a) / T) / boltzmannPartition π₀ T f s

/-- Definitional formula for `boltzmannPolicy`. -/
lemma boltzmannPolicy_def (π₀ : Matrix S A ℝ) (T : ℝ) (f : S × A → ℝ) :
    boltzmannPolicy π₀ T f =
      Matrix.of fun s a ↦ π₀ s a * Real.exp (f (s, a) / T) / boltzmannPartition π₀ T f s := (rfl)

/-- Entrywise evaluation of `boltzmannPolicy`. -/
@[simp, grind =]
lemma boltzmannPolicy_apply (π₀ : Matrix S A ℝ) (T : ℝ) (f : S × A → ℝ) (s : S) (a : A) :
    boltzmannPolicy π₀ T f s a =
      π₀ s a * Real.exp (f (s, a) / T) / boltzmannPartition π₀ T f s := (rfl)

/-- Strict positivity of `boltzmannPartition` when `π₀` is row-stochastic. -/
theorem boltzmannPartition_pos {π₀ : Matrix S A ℝ} (hπ₀ : IsStochasticMatrix π₀)
    (T : ℝ) (f : S × A → ℝ) (s : S) : 0 < boltzmannPartition π₀ T f s := by
  have hex : ∃ a ∈ (Finset.univ : Finset A), 0 < π₀ s a := by
    by_contra! hle; linarith [hπ₀.row_sum s, Finset.sum_nonpos fun a ha ↦ hle a ha]
  obtain ⟨a₀, ha₀, hpos⟩ := hex
  exact Finset.sum_pos' (fun a _ ↦ mul_nonneg (hπ₀.nonneg s a) (Real.exp_pos _).le)
    ⟨a₀, ha₀, mul_pos hpos (Real.exp_pos _)⟩

/-- `boltzmannPolicy π₀ T f` is row-stochastic whenever `π₀` is row-stochastic. -/
theorem isStochasticMatrix_boltzmannPolicy {π₀ : Matrix S A ℝ} (hπ₀ : IsStochasticMatrix π₀)
    (T : ℝ) (f : S × A → ℝ) : IsStochasticMatrix (boltzmannPolicy π₀ T f) := by
  rw [isStochasticMatrix_iff]
  refine ⟨fun s a ↦ div_nonneg (mul_nonneg (hπ₀.nonneg s a) (Real.exp_pos _).le)
    (boltzmannPartition_pos hπ₀ T f s).le, fun s ↦ ?_⟩
  simp only [boltzmannPolicy_apply, ← Finset.sum_div]
  exact div_self (boltzmannPartition_pos hπ₀ T f s).ne'

/-- At `f = 0`, the Boltzmann policy equals the reference policy `π₀`. -/
theorem boltzmannPolicy_zero {π₀ : Matrix S A ℝ} (hπ₀ : IsStochasticMatrix π₀) (T : ℝ) :
    boltzmannPolicy π₀ T 0 = π₀ := by
  ext s a; simp [boltzmannPolicy_apply, boltzmannPartition_apply, hπ₀.row_sum s]

/-- Strict positivity of `boltzmannPolicy` where `π₀ s a > 0`. -/
theorem boltzmannPolicy_pos {π₀ : Matrix S A ℝ} (hπ₀ : IsStochasticMatrix π₀)
    (T : ℝ) (f : S × A → ℝ) {s : S} {a : A} (ha : 0 < π₀ s a) :
    0 < boltzmannPolicy π₀ T f s a :=
  div_pos (mul_pos ha (Real.exp_pos _)) (boltzmannPartition_pos hπ₀ T f s)

/-- Adding a state-only function `g(s)` leaves `boltzmannPolicy` unchanged. -/
theorem boltzmannPolicy_add_state (π₀ : Matrix S A ℝ) (T : ℝ) (f : S × A → ℝ) (g : S → ℝ) :
    boltzmannPolicy π₀ T (fun sa ↦ f sa + g sa.1) = boltzmannPolicy π₀ T f := by
  ext s a
  have hpart : boltzmannPartition π₀ T (fun sa ↦ f sa + g sa.1) s =
      boltzmannPartition π₀ T f s * Real.exp (g s / T) := by
    simp only [boltzmannPartition_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun b _ ↦ by rw [add_div, Real.exp_add, mul_assoc]
  rw [boltzmannPolicy_apply, boltzmannPolicy_apply, hpart, add_div, Real.exp_add, ← mul_assoc,
    mul_div_mul_right _ _ (Real.exp_ne_zero _)]

end BoltzmannPolicy

section RegularizedReturnDefs

variable {S A : Type*} [Fintype A]

/-- State-wise KL regularization penalty $K(\pi, s) = T\,\mathrm{KL}(\pi(s)\,\|\,\pi_0(s))$. -/
noncomputable def klPenalty (π₀ : Matrix S A ℝ) (T : ℝ) (π : Matrix S A ℝ) (s : S) : ℝ :=
  T * discreteKLDiv (π s) (π₀ s)

/-- Definitional formula for `klPenalty`. -/
lemma klPenalty_def (π₀ : Matrix S A ℝ) (T : ℝ) (π : Matrix S A ℝ) :
    klPenalty π₀ T π = fun s ↦ T * discreteKLDiv (π s) (π₀ s) := (rfl)

/-- Pointwise evaluation of `klPenalty`. -/
@[simp, grind =]
lemma klPenalty_apply (π₀ : Matrix S A ℝ) (T : ℝ) (π : Matrix S A ℝ) (s : S) :
    klPenalty π₀ T π s = T * discreteKLDiv (π s) (π₀ s) := (rfl)

/-- KL-regularized reward $\bar r(s, a) = r(s, a) - T\,\mathrm{KL}(\pi(s)\,\|\,\pi_0(s))$. -/
noncomputable def regularizedReward (π₀ : Matrix S A ℝ) (T : ℝ) (r : S → A → ℝ)
    (π : Matrix S A ℝ) (s : S) (a : A) : ℝ :=
  r s a - klPenalty π₀ T π s

/-- Definitional formula for `regularizedReward`. -/
lemma regularizedReward_def (π₀ : Matrix S A ℝ) (T : ℝ) (r : S → A → ℝ) (π : Matrix S A ℝ) :
    regularizedReward π₀ T r π = fun s a ↦ r s a - klPenalty π₀ T π s := (rfl)

/-- Entrywise evaluation of `regularizedReward`. -/
@[simp, grind =]
lemma regularizedReward_apply (π₀ : Matrix S A ℝ) (T : ℝ) (r : S → A → ℝ)
    (π : Matrix S A ℝ) (s : S) (a : A) :
    regularizedReward π₀ T r π s a = r s a - klPenalty π₀ T π s := (rfl)

variable [Fintype S]

/-- Regularized return $G^\pi_r = \sum_s \rho_S(s) V^\pi_{\bar r}(s)$. -/
noncomputable def regularizedReturn (P : S → A → S → ℝ) (ρ : S × A → ℝ) (π₀ : Matrix S A ℝ)
    (γ T : ℝ) (r : S → A → ℝ) (π : Matrix S A ℝ) : ℝ :=
  ∑ s : S, stationaryStateMarginal ρ s * valueFunction P (regularizedReward π₀ T r π) γ π s

/-- Definitional formula for `regularizedReturn`. -/
lemma regularizedReturn_def (P : S → A → S → ℝ) (ρ : S × A → ℝ) (π₀ : Matrix S A ℝ)
    (γ T : ℝ) (r : S → A → ℝ) (π : Matrix S A ℝ) :
    regularizedReturn P ρ π₀ γ T r π =
      ∑ s : S, stationaryStateMarginal ρ s *
        valueFunction P (regularizedReward π₀ T r π) γ π s := (rfl)

/-- A stochastic policy `π` is regularized-optimal (for `0 ≤ γ < 1` and `0 ≤ T`) if it is
absolutely continuous with respect to `π₀` whenever `0 < T` and maximizes `regularizedReturn`
among all such stochastic policies. -/
def IsRegularizedOptimal (P : S → A → S → ℝ) (ρ : S × A → ℝ) (π₀ : Matrix S A ℝ)
    (γ T : ℝ) (r : S → A → ℝ) (π : Matrix S A ℝ) : Prop :=
  0 ≤ γ ∧ γ < 1 ∧ 0 ≤ T ∧ IsStochasticMatrix π ∧
    (0 < T → ∀ s a, π₀ s a = 0 → π s a = 0) ∧
    ∀ π' : Matrix S A ℝ, IsStochasticMatrix π' →
      (0 < T → ∀ s a, π₀ s a = 0 → π' s a = 0) →
      regularizedReturn P ρ π₀ γ T r π' ≤ regularizedReturn P ρ π₀ γ T r π

/-- Definitional formula for `IsRegularizedOptimal`. -/
lemma isRegularizedOptimal_def (P : S → A → S → ℝ) (ρ : S × A → ℝ) (π₀ : Matrix S A ℝ)
    (γ T : ℝ) (r : S → A → ℝ) (π : Matrix S A ℝ) :
    IsRegularizedOptimal P ρ π₀ γ T r π ↔
      0 ≤ γ ∧ γ < 1 ∧ 0 ≤ T ∧ IsStochasticMatrix π ∧
        (0 < T → ∀ s a, π₀ s a = 0 → π s a = 0) ∧
        ∀ π' : Matrix S A ℝ, IsStochasticMatrix π' →
          (0 < T → ∀ s a, π₀ s a = 0 → π' s a = 0) →
          regularizedReturn P ρ π₀ γ T r π' ≤ regularizedReturn P ρ π₀ γ T r π := Iff.rfl

/-- Unfolding equivalence for `IsRegularizedOptimal`. -/
@[simp, grind =]
lemma isRegularizedOptimal_iff {P : S → A → S → ℝ} {ρ : S × A → ℝ} {π₀ : Matrix S A ℝ}
    {γ T : ℝ} {r : S → A → ℝ} {π : Matrix S A ℝ} :
    IsRegularizedOptimal P ρ π₀ γ T r π ↔
      0 ≤ γ ∧ γ < 1 ∧ 0 ≤ T ∧ IsStochasticMatrix π ∧
        (0 < T → ∀ s a, π₀ s a = 0 → π s a = 0) ∧
        ∀ π' : Matrix S A ℝ, IsStochasticMatrix π' →
          (0 < T → ∀ s a, π₀ s a = 0 → π' s a = 0) →
          regularizedReturn P ρ π₀ γ T r π' ≤ regularizedReturn P ρ π₀ γ T r π := Iff.rfl

/-- At the reference policy `π₀`, the KL penalty vanishes and `regularizedReturn` equals the
ordinary expected return. -/
theorem regularizedReturn_ref (P : S → A → S → ℝ) (ρ : S × A → ℝ) (π₀ : Matrix S A ℝ)
    (γ T : ℝ) (r : S → A → ℝ) :
    regularizedReturn P ρ π₀ γ T r π₀ =
      ∑ s : S, stationaryStateMarginal ρ s * valueFunction P r γ π₀ s := by
  have hrew : regularizedReward π₀ T r π₀ = r := by
    ext s a; simp [regularizedReward_apply, klPenalty_apply, discreteKLDiv_self]
  rw [regularizedReturn_def, hrew]

private lemma valueFunction_sub {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    (r₁ r₂ : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π) (s : S) :
    valueFunction P (r₁ - r₂) γ π s =
      valueFunction P r₁ γ π s - valueFunction P r₂ γ π s := by
  have hsub : r₁ - r₂ = r₁ + (-1 : ℝ) • r₂ := by ext u b; simp [sub_eq_add_neg]
  rw [valueFunction_eq_sum_policy_mul_qValue hP _ hγ₀ hγ₁ hπ s,
    valueFunction_eq_sum_policy_mul_qValue hP r₁ hγ₀ hγ₁ hπ s,
    valueFunction_eq_sum_policy_mul_qValue hP r₂ hγ₀ hγ₁ hπ s, hsub,
    qValue_add hP r₁ ((-1 : ℝ) • r₂) hγ₀ hγ₁ hπ, qValue_smul hP (-1) r₂ hγ₀ hγ₁ hπ]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun a _ ↦ by ring

/-- Decomposition of `regularizedReturn` into expected unregularized return minus discounted KL
penalty value. -/
theorem regularizedReturn_eq_sub {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    (ρ : S × A → ℝ) (π₀ : Matrix S A ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (T : ℝ)
    (r : S → A → ℝ) {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π) :
    regularizedReturn P ρ π₀ γ T r π =
      (∑ s : S, stationaryStateMarginal ρ s * valueFunction P r γ π s) -
        ∑ s : S, stationaryStateMarginal ρ s *
          valueFunction P (fun s' _ ↦ klPenalty π₀ T π s') γ π s := by
  rw [regularizedReturn_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hrew : regularizedReward π₀ T r π = r - fun s' _ ↦ klPenalty π₀ T π s' := by ext; rfl
  rw [hrew, valueFunction_sub hP r _ hγ₀ hγ₁ hπ s, mul_sub]

end RegularizedReturnDefs

section BoltzmannTaylorBounds

private lemma mvt_zero_le {h h' : ℝ → ℝ} {u B : ℝ} (hu : 0 ≤ u)
    (hderiv : ∀ t, HasDerivAt h (h' t) t) (hbound : ∀ t ∈ Set.Icc 0 u, |h' t| ≤ B) :
    |h u - h 0| ≤ B * u := by
  simpa [Real.norm_eq_abs, abs_of_nonneg hu] using
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Set.Icc 0 u) (f := h) (f' := h')
      (C := B) (x := 0) (y := u) (fun t _ ↦ (hderiv t).hasDerivWithinAt)
      (fun t ht ↦ by simpa [Real.norm_eq_abs] using hbound t ht)
      (convex_Icc 0 u) (Set.left_mem_Icc.mpr hu) (Set.right_mem_Icc.mpr hu)

private lemma nonneg_of_deriv_nonneg {g g' : ℝ → ℝ} {u : ℝ} (hu : 0 ≤ u) (hg0 : g 0 = 0)
    (hderiv : ∀ t, HasDerivAt g (g' t) t) (hnonneg : ∀ t ∈ Set.Icc 0 u, 0 ≤ g' t) :
    0 ≤ g u := by
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 u)
    (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hderiv t).hasDerivWithinAt) fun t ht ↦ hnonneg t (interior_subset ht)
  linarith [hmono (Set.left_mem_Icc.mpr hu) (Set.right_mem_Icc.mpr hu) hu]

private lemma abs_le_of_deriv_le_pow {d d' : ℝ → ℝ} {k : ℕ} {u B : ℝ} (hu : 0 ≤ u)
    (hd0 : d 0 = 0) (hd : ∀ t, HasDerivAt d (d' t) t)
    (hb : ∀ t ∈ Set.Icc 0 u, |d' t| ≤ B * t ^ k) :
    |d u| ≤ B / (k + 1 : ℝ) * u ^ (k + 1) := by
  have hq : ∀ t, HasDerivAt (fun x : ℝ ↦ B / (k + 1 : ℝ) * x ^ (k + 1)) (B * t ^ k) t := fun t ↦
    ((hasDerivAt_pow (k + 1) t).const_mul (B / (k + 1 : ℝ))).congr_deriv (by
      have hk : (k + 1 : ℝ) ≠ 0 := by positivity
      push_cast; field_simp [hk])
  have h1 := nonneg_of_deriv_nonneg (g := fun x ↦ B / (k + 1 : ℝ) * x ^ (k + 1) + d x)
    (g' := fun t ↦ B * t ^ k + d' t) hu (by simp [hd0]) (fun t ↦ (hq t).add (hd t))
    fun t ht ↦ by linarith [(abs_le.mp (hb t ht)).1]
  have h2 := nonneg_of_deriv_nonneg (g := fun x ↦ B / (k + 1 : ℝ) * x ^ (k + 1) - d x)
    (g' := fun t ↦ B * t ^ k - d' t) hu (by simp [hd0]) (fun t ↦ (hq t).sub (hd t))
    fun t ht ↦ by linarith [(abs_le.mp (hb t ht)).2]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma taylor_two_le {h h' h'' : ℝ → ℝ} {u B : ℝ} (hu : 0 ≤ u)
    (hd1 : ∀ t, HasDerivAt h (h' t) t) (hd2 : ∀ t, HasDerivAt h' (h'' t) t)
    (hb : ∀ t ∈ Set.Icc 0 u, |h'' t| ≤ B) :
    |h u - h 0 - u * h' 0| ≤ B / 2 * u ^ 2 := by
  have hd1_le : ∀ t ∈ Set.Icc 0 u, |h' t - h' 0| ≤ B * t ^ 1 := fun t ht ↦ by
    simpa using mvt_zero_le ht.1 hd2 fun x hx ↦ hb x ⟨hx.1, hx.2.trans ht.2⟩
  have hrem := abs_le_of_deriv_le_pow (k := 1) (B := B)
    (d := fun t ↦ h t - h 0 - t * h' 0) (d' := fun t ↦ h' t - h' 0) hu (by ring)
    (fun t ↦ (((hd1 t).sub_const (h 0)).sub ((hasDerivAt_id' t).mul_const (h' 0))).congr_deriv
      (by ring)) hd1_le
  simpa [(by norm_num : (1 : ℝ) + 1 = 2)] using hrem

private lemma hasDerivAt_exp_mul (c u : ℝ) :
    HasDerivAt (fun x ↦ Real.exp (x * c)) (Real.exp (u * c) * c) u :=
  (((hasDerivAt_id' u).mul_const c).exp).congr_deriv (by ring)

/-- A global $C / T^2$ bound for all $T > 0$ implies $g(T) = O(1 / T^2)$ as $T \to \infty$. -/
theorem isBigO_inv_sq_of_bound {g : ℝ → ℝ} (C : ℝ)
    (h : ∀ T : ℝ, 0 < T → |g T| ≤ C / T ^ 2) :
    g =O[atTop] (fun T : ℝ ↦ 1 / T ^ 2) := by
  rw [isBigO_iff]
  refine ⟨C, Filter.eventually_atTop.mpr ⟨1, fun T hT1 ↦ ?_⟩⟩
  simpa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg T), div_eq_mul_inv] using h T (by linarith)

section SoftmaxSlice

variable {S A : Type*} [Fintype A]

private lemma sum_abs_eq_sign {v : A → ℝ} :
    ∃ σ : A → ℝ, (∀ a, |σ a| = 1) ∧ ∑ a : A, σ a * v a = ∑ a : A, |v a| := by
  refine ⟨fun a ↦ if 0 ≤ v a then 1 else -1, fun a ↦ by dsimp; split_ifs <;> norm_num, ?_⟩
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  dsimp; split_ifs with h
  · rw [one_mul, abs_of_nonneg h]
  · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]

private noncomputable def softZ (π₀ : Matrix S A ℝ) (f : S × A → ℝ) (s : S) (u : ℝ) : ℝ :=
  boltzmannPartition π₀ 1 (fun sa ↦ u * f sa) s

private noncomputable def softP (π₀ : Matrix S A ℝ) (f : S × A → ℝ) (s : S) (u : ℝ) (a : A) : ℝ :=
  boltzmannPolicy π₀ 1 (fun sa ↦ u * f sa) s a

private noncomputable def softMean (π₀ : Matrix S A ℝ) (f : S × A → ℝ) (s : S) (u : ℝ) : ℝ :=
  ∑ a : A, softP π₀ f s u a * f (s, a)

private noncomputable def softVar (π₀ : Matrix S A ℝ) (f : S × A → ℝ) (s : S) (u : ℝ) : ℝ :=
  ∑ a : A, softP π₀ f s u a * (f (s, a) - softMean π₀ f s u) ^ 2

private lemma softZ_eq_partition (π₀ : Matrix S A ℝ) (T : ℝ) (f : S × A → ℝ) (s : S) :
    softZ π₀ f s (1 / T) = boltzmannPartition π₀ T f s := by
  simp only [softZ, boltzmannPartition_apply, div_one, one_div_mul_eq_div]

private lemma softP_eq_policy (π₀ : Matrix S A ℝ) (T : ℝ) (f : S × A → ℝ) (s : S) (a : A) :
    softP π₀ f s (1 / T) a = boltzmannPolicy π₀ T f s a := by
  simp only [softP, boltzmannPolicy_apply, div_one, one_div_mul_eq_div,
    ← softZ_eq_partition π₀ T f s, softZ]

private lemma softZ_pos {π₀ : Matrix S A ℝ} (hπ₀ : IsStochasticMatrix π₀)
    (f : S × A → ℝ) (s : S) (u : ℝ) : 0 < softZ π₀ f s u :=
  boltzmannPartition_pos hπ₀ 1 _ s

private lemma softP_nonneg {π₀ : Matrix S A ℝ} (hπ₀ : IsStochasticMatrix π₀)
    (f : S × A → ℝ) (s : S) (u : ℝ) (a : A) : 0 ≤ softP π₀ f s u a :=
  (isStochasticMatrix_boltzmannPolicy hπ₀ 1 _).nonneg s a

private lemma sum_softP {π₀ : Matrix S A ℝ} (hπ₀ : IsStochasticMatrix π₀)
    (f : S × A → ℝ) (s : S) (u : ℝ) : ∑ a : A, softP π₀ f s u a = 1 :=
  (isStochasticMatrix_boltzmannPolicy hπ₀ 1 _).row_sum s

private lemma sum_softP_mul_centered {π₀ : Matrix S A ℝ} (hπ₀ : IsStochasticMatrix π₀)
    (f : S × A → ℝ) (s : S) (u : ℝ) :
    ∑ a : A, softP π₀ f s u a * (f (s, a) - softMean π₀ f s u) = 0 := by
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_softP hπ₀ f s u, one_mul]
  exact sub_self _

private lemma soft_zero {π₀ : Matrix S A ℝ} (hπ₀ : IsStochasticMatrix π₀)
    (f : S × A → ℝ) (s : S) :
    softZ π₀ f s 0 = 1 ∧ (∀ a, softP π₀ f s 0 a = π₀ s a) ∧
      softMean π₀ f s 0 = policyAvg π₀ f s ∧
      softVar π₀ f s 0 = ∑ a : A, π₀ s a * (f (s, a) - policyAvg π₀ f s) ^ 2 := by
  have hz : softZ π₀ f s 0 = 1 := by simp [softZ, hπ₀.row_sum s]
  have hp : ∀ a, softP π₀ f s 0 a = π₀ s a := fun a ↦ by simp [softP, hπ₀.row_sum s]
  have hm : softMean π₀ f s 0 = policyAvg π₀ f s := by simp [softMean, hp, policyAvg_def]
  exact ⟨hz, hp, hm, by simp [softVar, hp, hm]⟩

private lemma hasDerivAt_softZ {π₀ : Matrix S A ℝ} (hπ₀ : IsStochasticMatrix π₀)
    (f : S × A → ℝ) (s : S) (u : ℝ) :
    HasDerivAt (softZ π₀ f s) (softZ π₀ f s u * softMean π₀ f s u) u := by
  have hz := (softZ_pos hπ₀ f s u).ne'
  have heq : softZ π₀ f s = fun x ↦ ∑ a : A, π₀ s a * Real.exp (x * f (s, a)) := by
    ext x; simp [softZ]
  rw [heq]
  refine (HasDerivAt.fun_sum fun a _ ↦
    (hasDerivAt_exp_mul (f (s, a)) u).const_mul (π₀ s a)).congr_deriv ?_
  simp only [softMean, softP, boltzmannPolicy_apply, boltzmannPartition_apply, div_one,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by
    simp only [softZ, boltzmannPartition_apply, div_one] at hz; field_simp [hz]

private lemma hasDerivAt_log_softZ {π₀ : Matrix S A ℝ} (hπ₀ : IsStochasticMatrix π₀)
    (f : S × A → ℝ) (s : S) (u : ℝ) :
    HasDerivAt (fun x ↦ Real.log (softZ π₀ f s x)) (softMean π₀ f s u) u := by
  have hz := (softZ_pos hπ₀ f s u).ne'
  exact ((hasDerivAt_softZ hπ₀ f s u).log hz).congr_deriv (by field_simp [hz])

private lemma hasDerivAt_softP {π₀ : Matrix S A ℝ} (hπ₀ : IsStochasticMatrix π₀)
    (f : S × A → ℝ) (s : S) (a : A) (u : ℝ) :
    HasDerivAt (fun x ↦ softP π₀ f s x a)
      (softP π₀ f s u a * (f (s, a) - softMean π₀ f s u)) u := by
  have hz := (softZ_pos hπ₀ f s u).ne'
  have heq : (fun x ↦ softP π₀ f s x a) =
      fun x ↦ π₀ s a * Real.exp (x * f (s, a)) / softZ π₀ f s x := by
    ext x; simp [softP, softZ]
  rw [heq]
  refine (((hasDerivAt_exp_mul (f (s, a)) u).const_mul (π₀ s a)).div
    (hasDerivAt_softZ hπ₀ f s u) hz).congr_deriv ?_
  have hsp : softP π₀ f s u a = π₀ s a * Real.exp (u * f (s, a)) / softZ π₀ f s u := by
    simp [softP, softZ]
  rw [hsp]; field_simp [hz]

private lemma hasDerivAt_softMean {π₀ : Matrix S A ℝ} (hπ₀ : IsStochasticMatrix π₀)
    (f : S × A → ℝ) (s : S) (u : ℝ) :
    HasDerivAt (softMean π₀ f s) (softVar π₀ f s u) u := by
  refine (HasDerivAt.fun_sum fun a _ ↦
    (hasDerivAt_softP hπ₀ f s a u).mul_const (f (s, a))).congr_deriv ?_
  have h0 : (∑ a : A, softP π₀ f s u a * (f (s, a) - softMean π₀ f s u)) *
      softMean π₀ f s u = 0 := by rw [sum_softP_mul_centered hπ₀ f s u, zero_mul]
  calc ∑ a : A, softP π₀ f s u a * (f (s, a) - softMean π₀ f s u) * f (s, a)
      = ∑ a : A, softP π₀ f s u a * (f (s, a) - softMean π₀ f s u) ^ 2 +
          (∑ a : A, softP π₀ f s u a * (f (s, a) - softMean π₀ f s u)) *
            softMean π₀ f s u := by
          rw [Finset.sum_mul, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun a _ ↦ by ring
    _ = softVar π₀ f s u := by rw [h0, add_zero]; rfl

private lemma hasDerivAt_sub_softMean {π₀ : Matrix S A ℝ} (hπ₀ : IsStochasticMatrix π₀)
    (f : S × A → ℝ) (s : S) (a : A) (u : ℝ) :
    HasDerivAt (fun x ↦ f (s, a) - softMean π₀ f s x) (-softVar π₀ f s u) u :=
  ((hasDerivAt_const u (f (s, a))).sub (hasDerivAt_softMean hπ₀ f s u)).congr_deriv (by ring)

private lemma hasDerivAt_softP_deriv {π₀ : Matrix S A ℝ} (hπ₀ : IsStochasticMatrix π₀)
    (f : S × A → ℝ) (s : S) (a : A) (u : ℝ) :
    HasDerivAt (fun x ↦ softP π₀ f s x a * (f (s, a) - softMean π₀ f s x))
      (softP π₀ f s u a * (f (s, a) - softMean π₀ f s u) ^ 2 -
        softP π₀ f s u a * softVar π₀ f s u) u :=
  ((hasDerivAt_softP hπ₀ f s a u).mul (hasDerivAt_sub_softMean hπ₀ f s a u)).congr_deriv (by ring)

private lemma hasDerivAt_softVar {π₀ : Matrix S A ℝ} (hπ₀ : IsStochasticMatrix π₀)
    (f : S × A → ℝ) (s : S) (u : ℝ) :
    HasDerivAt (softVar π₀ f s)
      (∑ a : A, softP π₀ f s u a * (f (s, a) - softMean π₀ f s u) ^ 3) u := by
  have hterm : ∀ a : A, HasDerivAt
      (fun x ↦ softP π₀ f s x a * (f (s, a) - softMean π₀ f s x) ^ 2)
      (softP π₀ f s u a * (f (s, a) - softMean π₀ f s u) ^ 3 -
        2 * softVar π₀ f s u * (softP π₀ f s u a * (f (s, a) - softMean π₀ f s u))) u :=
    fun a ↦ ((hasDerivAt_softP hπ₀ f s a u).mul
      ((hasDerivAt_sub_softMean hπ₀ f s a u).pow 2)).congr_deriv
      (by simp only [Pi.pow_apply]; push_cast; ring)
  refine (HasDerivAt.fun_sum fun a _ ↦ hterm a).congr_deriv ?_
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_softP_mul_centered hπ₀ f s u, mul_zero,
    sub_zero]

private lemma discreteKLDiv_softP_eq {π₀ : Matrix S A ℝ} (hπ₀ : IsStochasticMatrix π₀)
    (f : S × A → ℝ) (s : S) (u : ℝ) :
    discreteKLDiv (softP π₀ f s u) (π₀ s) =
      u * softMean π₀ f s u - Real.log (softZ π₀ f s u) := by
  rw [discreteKLDiv_def]
  have hz_pos := softZ_pos hπ₀ f s u
  have hterm : ∀ a : A, (if softP π₀ f s u a = 0 then 0
      else softP π₀ f s u a * Real.log (softP π₀ f s u a / π₀ s a)) =
        softP π₀ f s u a * (u * f (s, a) - Real.log (softZ π₀ f s u)) := fun a ↦ by
    have hsp : softP π₀ f s u a = π₀ s a * Real.exp (u * f (s, a)) / softZ π₀ f s u := by
      simp [softP, softZ]
    by_cases h0 : π₀ s a = 0
    · simp [hsp, h0]
    · have hp_pos : 0 < softP π₀ f s u a := by
        rw [hsp]
        exact div_pos (mul_pos (lt_of_le_of_ne (hπ₀.nonneg s a) (Ne.symm h0)) (Real.exp_pos _))
          hz_pos
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp_pos.ne']
      congr 1
      have hdiv : softP π₀ f s u a / π₀ s a = Real.exp (u * f (s, a)) / softZ π₀ f s u := by
        rw [hsp]; field_simp [h0, hz_pos.ne']
      rw [hdiv, Real.log_div (Real.exp_ne_zero _) hz_pos.ne', Real.log_exp]
  simp_rw [hterm, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_softP hπ₀ f s u, one_mul]
  congr 1; simp only [softMean, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma hasDerivAt_softKL {π₀ : Matrix S A ℝ} (hπ₀ : IsStochasticMatrix π₀)
    (f : S × A → ℝ) (s : S) (u : ℝ) :
    HasDerivAt (fun x ↦ discreteKLDiv (softP π₀ f s x) (π₀ s)) (u * softVar π₀ f s u) u := by
  rw [show (fun x ↦ discreteKLDiv (softP π₀ f s x) (π₀ s)) =
    fun x ↦ x * softMean π₀ f s x - Real.log (softZ π₀ f s x) from
      funext fun x ↦ discreteKLDiv_softP_eq hπ₀ f s x]
  exact (((hasDerivAt_id' u).mul (hasDerivAt_softMean hπ₀ f s u)).sub
    (hasDerivAt_log_softZ hπ₀ f s u)).congr_deriv (by ring)

private lemma soft_slice_bounds {π₀ : Matrix S A ℝ} (hπ₀ : IsStochasticMatrix π₀)
    (f : S × A → ℝ) (s : S) (u : ℝ) :
    (∀ a, |f (s, a) - softMean π₀ f s u| ≤ 2 * ‖fun b : A ↦ f (s, b)‖) ∧
      0 ≤ softVar π₀ f s u ∧ softVar π₀ f s u ≤ ‖fun b : A ↦ f (s, b)‖ ^ 2 := by
  let M := ‖fun b : A ↦ f (s, b)‖
  have hfa : ∀ b : A, |f (s, b)| ≤ M := fun b ↦ by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (fun c : A ↦ f (s, c)) b
  have hmean : |softMean π₀ f s u| ≤ M := by
    calc |softMean π₀ f s u|
        ≤ ∑ b : A, softP π₀ f s u b * |f (s, b)| :=
          (Finset.abs_sum_le_sum_abs _ _).trans_eq <| Finset.sum_congr rfl fun b _ ↦ by
            rw [abs_mul, abs_of_nonneg (softP_nonneg hπ₀ f s u b)]
      _ ≤ ∑ b : A, softP π₀ f s u b * M := Finset.sum_le_sum fun b _ ↦
          mul_le_mul_of_nonneg_left (hfa b) (softP_nonneg hπ₀ f s u b)
      _ = M := by rw [← Finset.sum_mul, sum_softP hπ₀ f s u, one_mul]
  refine ⟨fun a ↦ (abs_sub _ _).trans (by linarith [hfa a]),
    Finset.sum_nonneg fun a _ ↦ mul_nonneg (softP_nonneg hπ₀ f s u a) (sq_nonneg _), ?_⟩
  have hexp : softVar π₀ f s u =
      (∑ a : A, softP π₀ f s u a * f (s, a) ^ 2) - (softMean π₀ f s u) ^ 2 := by
    have h1 : ∑ a : A, softP π₀ f s u a * (f (s, a) - softMean π₀ f s u) ^ 2 =
        (∑ a : A, softP π₀ f s u a * f (s, a) ^ 2) -
          2 * softMean π₀ f s u * (∑ a : A, softP π₀ f s u a * f (s, a)) +
          (softMean π₀ f s u) ^ 2 * (∑ a : A, softP π₀ f s u a) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ ↦ by ring
    rw [softVar, h1, sum_softP hπ₀ f s u]; dsimp [softMean]; ring
  calc softVar π₀ f s u
      ≤ ∑ a : A, softP π₀ f s u a * f (s, a) ^ 2 := by
        linarith [hexp, sq_nonneg (softMean π₀ f s u)]
    _ ≤ ∑ a : A, softP π₀ f s u a * M ^ 2 := Finset.sum_le_sum fun a _ ↦
        mul_le_mul_of_nonneg_left (by nlinarith [hfa a, abs_nonneg (f (s, a)), sq_abs (f (s, a))])
          (softP_nonneg hπ₀ f s u a)
    _ = M ^ 2 := by rw [← Finset.sum_mul, sum_softP hπ₀ f s u, one_mul]

private lemma slice_policy_bounds {π₀ : Matrix S A ℝ} (hπ₀ : IsStochasticMatrix π₀)
    {T : ℝ} (hT : 0 < T) (f : S × A → ℝ) (s : S) :
    (∑ a : A, |boltzmannPolicy π₀ T f s a - π₀ s a| ≤ 2 * ‖fun b : A ↦ f (s, b)‖ / T) ∧
      (∑ a : A, |boltzmannPolicy π₀ T f s a -
          π₀ s a * (1 + f (s, a) / T - policyAvg π₀ f s / T)| ≤
        ‖fun b : A ↦ f (s, b)‖ ^ 2 / T ^ 2) ∧
      klPenalty π₀ T (boltzmannPolicy π₀ T f) s ≤ (1 / 2) * ‖fun b : A ↦ f (s, b)‖ ^ 2 / T ∧
      |klPenalty π₀ T (boltzmannPolicy π₀ T f) s -
          (1 / (2 * T)) * ∑ a : A, π₀ s a * (f (s, a) - policyAvg π₀ f s) ^ 2| ≤
        (8 / 3) * ‖fun b : A ↦ f (s, b)‖ ^ 3 / T ^ 2 := by
  let M := ‖fun b : A ↦ f (s, b)‖
  have hu : 0 ≤ (1 / T : ℝ) := one_div_nonneg.mpr hT.le
  have hz := soft_zero hπ₀ f s
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨σ, hσ, hsum⟩ := sum_abs_eq_sign (v := fun a ↦ boltzmannPolicy π₀ T f s a - π₀ s a)
    have hmvt := mvt_zero_le (h := fun u ↦ ∑ a : A, σ a * softP π₀ f s u a) (B := 2 * M) hu
      (fun t ↦ HasDerivAt.fun_sum fun a _ ↦ (hasDerivAt_softP hπ₀ f s a t).const_mul (σ a))
      fun t _ ↦ by
        calc |∑ a : A, σ a * (softP π₀ f s t a * (f (s, a) - softMean π₀ f s t))|
            ≤ ∑ a : A, softP π₀ f s t a * (2 * M) :=
              (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun a _ ↦ by
                rw [abs_mul, hσ a, one_mul, abs_mul, abs_of_nonneg (softP_nonneg hπ₀ f s t a)]
                exact mul_le_mul_of_nonneg_left ((soft_slice_bounds hπ₀ f s t).1 a)
                  (softP_nonneg hπ₀ f s t a)
          _ = 2 * M := by rw [← Finset.sum_mul, sum_softP hπ₀ f s t, one_mul]
    have hdiff : (∑ a : A, σ a * softP π₀ f s (1 / T) a) - ∑ a : A, σ a * softP π₀ f s 0 a =
        ∑ a : A, |boltzmannPolicy π₀ T f s a - π₀ s a| := by
      rw [← hsum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ ↦ by rw [softP_eq_policy, hz.2.1, ← mul_sub]
    rw [← hdiff]
    exact (le_abs_self _).trans (hmvt.trans_eq (mul_one_div _ _))
  · obtain ⟨σ, hσ, hsum⟩ := sum_abs_eq_sign (v := fun a ↦ boltzmannPolicy π₀ T f s a -
      π₀ s a * (1 + f (s, a) / T - policyAvg π₀ f s / T))
    have htay := taylor_two_le (B := 2 * M ^ 2) hu
      (fun t ↦ HasDerivAt.fun_sum fun a _ ↦ (hasDerivAt_softP hπ₀ f s a t).const_mul (σ a))
      (fun t ↦ HasDerivAt.fun_sum fun a _ ↦ (hasDerivAt_softP_deriv hπ₀ f s a t).const_mul (σ a))
      fun t _ ↦ by
        have hv := (soft_slice_bounds hπ₀ f s t).2
        calc |∑ a : A, σ a * (softP π₀ f s t a * (f (s, a) - softMean π₀ f s t) ^ 2 -
                softP π₀ f s t a * softVar π₀ f s t)|
            ≤ ∑ a : A, (softP π₀ f s t a * (f (s, a) - softMean π₀ f s t) ^ 2 +
                softP π₀ f s t a * softVar π₀ f s t) :=
              (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun a _ ↦ by
                rw [abs_mul, hσ a, one_mul]
                exact (abs_sub _ _).trans (by
                  rw [abs_of_nonneg (mul_nonneg (softP_nonneg hπ₀ f s t a) (sq_nonneg _)),
                    abs_of_nonneg (mul_nonneg (softP_nonneg hπ₀ f s t a) hv.1)])
          _ = 2 * softVar π₀ f s t := by
                rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_softP hπ₀ f s t, one_mul]
                dsimp [softVar]; ring
          _ ≤ 2 * M ^ 2 := by linarith [hv.2]
    have hdiff : (∑ a : A, σ a * softP π₀ f s (1 / T) a) - (∑ a : A, σ a * softP π₀ f s 0 a) -
        (1 / T) * ∑ a : A, σ a * (softP π₀ f s 0 a * (f (s, a) - softMean π₀ f s 0)) =
        ∑ a : A, |boltzmannPolicy π₀ T f s a -
          π₀ s a * (1 + f (s, a) / T - policyAvg π₀ f s / T)| := by
      rw [← hsum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ ↦ by rw [softP_eq_policy, hz.2.1, hz.2.2.1]; ring
    rw [← hdiff]
    exact (le_abs_self _).trans (htay.trans_eq (by ring))
  · let K : ℝ → ℝ := fun u ↦ discreteKLDiv (softP π₀ f s u) (π₀ s)
    have hK0 : K 0 = 0 := by
      have h0 : softP π₀ f s 0 = π₀ s := funext hz.2.1; simp [K, h0, discreteKLDiv_self]
    have hKle : K (1 / T) ≤ M ^ 2 / 2 * (1 / T) ^ 2 := by
      have habs := abs_le_of_deriv_le_pow (k := 1) (B := M ^ 2) hu hK0
        (hasDerivAt_softKL hπ₀ f s) fun t ht ↦ by
          have hv := (soft_slice_bounds hπ₀ f s t).2
          rw [abs_of_nonneg (mul_nonneg ht.1 hv.1), pow_one]; nlinarith [ht.1, hv.2]
      exact (le_abs_self _).trans (by simpa [(by norm_num : (1 : ℝ) + 1 = 2)] using habs)
    have hpen : klPenalty π₀ T (boltzmannPolicy π₀ T f) s = T * K (1 / T) := by
      rw [klPenalty_apply]; congr 2; ext a; exact (softP_eq_policy π₀ T f s a).symm
    rw [hpen]
    exact (mul_le_mul_of_nonneg_left hKle hT.le).trans_eq (by dsimp only [M]; field_simp [hT.ne'])
  · let K : ℝ → ℝ := fun u ↦ discreteKLDiv (softP π₀ f s u) (π₀ s)
    have hK0 : K 0 = 0 := by
      have h0 : softP π₀ f s 0 = π₀ s := funext hz.2.1; simp [K, h0, discreteKLDiv_self]
    have hv_mvt : ∀ t : ℝ, 0 ≤ t → |softVar π₀ f s t - softVar π₀ f s 0| ≤ 8 * M ^ 3 * t :=
      fun t ht ↦ mvt_zero_le ht (hasDerivAt_softVar hπ₀ f s) fun x _ ↦ by
        calc |∑ a : A, softP π₀ f s x a * (f (s, a) - softMean π₀ f s x) ^ 3|
            ≤ ∑ a : A, softP π₀ f s x a * (2 * M) ^ 3 :=
              (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun a _ ↦ by
                rw [abs_mul, abs_of_nonneg (softP_nonneg hπ₀ f s x a), abs_pow]
                exact mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (abs_nonneg _) ((soft_slice_bounds hπ₀ f s x).1 a) 3)
                  (softP_nonneg hπ₀ f s x a)
          _ = 8 * M ^ 3 := by rw [← Finset.sum_mul, sum_softP hπ₀ f s x, one_mul]; ring
    let D : ℝ → ℝ := fun t ↦ K t - (1 / 2) * softVar π₀ f s 0 * t ^ 2
    have hD_deriv : ∀ t, HasDerivAt D (t * (softVar π₀ f s t - softVar π₀ f s 0)) t := fun t ↦ by
      have hp : HasDerivAt (fun x : ℝ ↦ (1 / 2) * softVar π₀ f s 0 * x ^ 2)
          (t * softVar π₀ f s 0) t :=
        ((hasDerivAt_pow 2 t).const_mul ((1 / 2) * softVar π₀ f s 0)).congr_deriv (by ring)
      exact ((hasDerivAt_softKL hπ₀ f s t).sub hp).congr_deriv (by ring)
    have hD_le : |D (1 / T)| ≤ 8 * M ^ 3 / 3 * (1 / T) ^ 3 := by
      have habs := abs_le_of_deriv_le_pow (k := 2) (B := 8 * M ^ 3) hu (by simp [D, hK0])
        hD_deriv fun t ht ↦ by rw [abs_mul, abs_of_nonneg ht.1]; nlinarith [ht.1, hv_mvt t ht.1]
      simpa [(by norm_num : (2 : ℝ) + 1 = 3)] using habs
    have hpen : klPenalty π₀ T (boltzmannPolicy π₀ T f) s = T * K (1 / T) := by
      rw [klPenalty_apply]; congr 2; ext a; exact (softP_eq_policy π₀ T f s a).symm
    have hlhs : klPenalty π₀ T (boltzmannPolicy π₀ T f) s -
        (1 / (2 * T)) * ∑ a : A, π₀ s a * (f (s, a) - policyAvg π₀ f s) ^ 2 =
        T * D (1 / T) := by rw [hpen, ← hz.2.2.2]; dsimp [D]; field_simp [hT.ne']
    rw [hlhs, abs_mul, abs_of_pos hT]
    exact (mul_le_mul_of_nonneg_left hD_le hT.le).trans_eq
      (by dsimp only [M]; field_simp [hT.ne'])

/-- Nonnegativity of the KL penalty $K(\mathrm{Bolt}_{\pi_0}(f), s)$ for $T \ge 0$. -/
theorem klPenalty_boltzmannPolicy_nonneg {π₀ : Matrix S A ℝ} (hπ₀ : IsStochasticMatrix π₀)
    {T : ℝ} (hT : 0 ≤ T) (f : S × A → ℝ) (s : S) :
    0 ≤ klPenalty π₀ T (boltzmannPolicy π₀ T f) s := by
  rw [klPenalty_apply]
  have hB := isStochasticMatrix_boltzmannPolicy hπ₀ T f
  refine mul_nonneg hT (discreteKLDiv_nonneg (hB.nonneg s) (hπ₀.nonneg s)
    (hB.row_sum s) (hπ₀.row_sum s) fun a ha ↦ ?_)
  simp [boltzmannPolicy_apply, ha]

/-- Asymptotic expansion $\mathrm{Bolt}_{\pi_0}(f)(s, a) =
\pi_0(s, a)(1 + f(s, a)/T - \bar f(s)/T) + O(1 / T^2)$ as $T \to \infty$. -/
theorem boltzmannPolicy_isBigO {π₀ : Matrix S A ℝ} (hπ₀ : IsStochasticMatrix π₀)
    (f : S × A → ℝ) (s : S) (a : A) :
    (fun T : ℝ ↦ boltzmannPolicy π₀ T f s a -
      π₀ s a * (1 + f (s, a) / T - policyAvg π₀ f s / T)) =O[atTop] (fun T : ℝ ↦ 1 / T ^ 2) :=
  isBigO_inv_sq_of_bound (‖fun b : A ↦ f (s, b)‖ ^ 2) fun _ hT ↦
    (Finset.single_le_sum (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ a)).trans
      (slice_policy_bounds hπ₀ hT f s).2.1

/-- Asymptotic expansion $K(\mathrm{Bolt}_{\pi_0}(f), s) =
\frac{1}{2T}\sum_a \pi_0(s, a)(f(s, a) - \bar f(s))^2 + O(1 / T^2)$ as $T \to \infty$. -/
theorem klPenalty_boltzmannPolicy_isBigO {π₀ : Matrix S A ℝ} (hπ₀ : IsStochasticMatrix π₀)
    (f : S × A → ℝ) (s : S) :
    (fun T : ℝ ↦ klPenalty π₀ T (boltzmannPolicy π₀ T f) s -
      (1 / (2 * T)) * ∑ a : A, π₀ s a * (f (s, a) - policyAvg π₀ f s) ^ 2)
      =O[atTop] (fun T : ℝ ↦ 1 / T ^ 2) :=
  isBigO_inv_sq_of_bound ((8 / 3) * ‖fun b : A ↦ f (s, b)‖ ^ 3) fun _ hT ↦
    (slice_policy_bounds hπ₀ hT f s).2.2.2

/-- Global quadratic remainder bound for the log-partition function:
$|T \log Z_s - \bar f(s)| \le \frac{1}{2} \lVert f(s, \cdot) \rVert^2 / T$ for all $T > 0$. -/
theorem abs_mul_log_boltzmannPartition_sub_policyAvg_le {π₀ : Matrix S A ℝ}
    (hπ₀ : IsStochasticMatrix π₀) {T : ℝ} (hT : 0 < T) (f : S × A → ℝ) (s : S) :
    |T * Real.log (boltzmannPartition π₀ T f s) - policyAvg π₀ f s| ≤
      (1 / 2) * ‖fun b : A ↦ f (s, b)‖ ^ 2 / T := by
  let M := ‖fun b : A ↦ f (s, b)‖
  have hz := soft_zero hπ₀ f s
  have htay := taylor_two_le (B := M ^ 2)
    (h := fun x ↦ Real.log (softZ π₀ f s x)) (h' := softMean π₀ f s) (h'' := softVar π₀ f s)
    (one_div_nonneg.mpr hT.le) (hasDerivAt_log_softZ hπ₀ f s) (hasDerivAt_softMean hπ₀ f s)
    fun t _ ↦ by have hv := (soft_slice_bounds hπ₀ f s t).2; rw [abs_of_nonneg hv.1]; exact hv.2
  have hlhs : T * Real.log (boltzmannPartition π₀ T f s) - policyAvg π₀ f s =
      T * (Real.log (softZ π₀ f s (1 / T)) - Real.log (softZ π₀ f s 0) -
        (1 / T) * softMean π₀ f s 0) := by
    rw [softZ_eq_partition, hz.1, Real.log_one, hz.2.2.1]; field_simp [hT.ne']; ring
  rw [hlhs, abs_mul, abs_of_pos hT]
  exact (mul_le_mul_of_nonneg_left htay hT.le).trans_eq (by dsimp only [M]; field_simp [hT.ne'])

/-- Gibbs variational inequality: for any stochastic policy `π` and strictly positive `π₀ s`,
$\sum_a \pi(a \mid s) q(a) - K(\pi, s) \le T \log \sum_a \pi_0(a \mid s) \exp(q(a) / T)$. -/
theorem gibbs_variational_le {π₀ : Matrix S A ℝ} (hπ₀ : IsStochasticMatrix π₀) {s : S}
    (hπ₀_pos : ∀ a, 0 < π₀ s a) {T : ℝ} (hT : 0 < T)
    {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π) (q : A → ℝ) :
    (∑ a : A, π s a * q a) - klPenalty π₀ T π s ≤
      T * Real.log (∑ a : A, π₀ s a * Real.exp (q a / T)) := by
  let f : S × A → ℝ := fun sa ↦ q sa.2
  let pStar := boltzmannPolicy π₀ T f s
  have hpStar_stoch := isStochasticMatrix_boltzmannPolicy hπ₀ T f
  have hpStar_pos : ∀ a, 0 < pStar a := fun a ↦ boltzmannPolicy_pos hπ₀ T f (hπ₀_pos a)
  have hZ_pos := boltzmannPartition_pos hπ₀ T f s
  have hkl_nonneg : 0 ≤ discreteKLDiv (π s) pStar :=
    discreteKLDiv_nonneg (hπ.nonneg s) (hpStar_stoch.nonneg s) (hπ.row_sum s)
      (hpStar_stoch.row_sum s) fun a ha ↦ absurd ha (hpStar_pos a).ne'
  have hkl_id : discreteKLDiv (π s) pStar =
      discreteKLDiv (π s) (π₀ s) - (1 / T) * (∑ a : A, π s a * q a) +
        Real.log (boltzmannPartition π₀ T f s) := by
    rw [discreteKLDiv_def, discreteKLDiv_def]
    have hterm : ∀ a : A, (if π s a = 0 then 0 else π s a * Real.log (π s a / pStar a)) =
        (if π s a = 0 then 0 else π s a * Real.log (π s a / π₀ s a)) -
          (1 / T) * (π s a * q a) + π s a * Real.log (boltzmannPartition π₀ T f s) := fun a ↦ by
      by_cases ha0 : π s a = 0
      · simp [ha0]
      · have ha_pos : 0 < π s a := lt_of_le_of_ne (hπ.nonneg s a) (Ne.symm ha0)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha0,
          ite_eq_right_iff.mpr fun h ↦ absurd h ha0]
        have hdiv : π s a / pStar a = (π s a / π₀ s a) /
            (Real.exp (q a / T) / boltzmannPartition π₀ T f s) := by
          simp only [pStar, boltzmannPolicy_apply, f]
          field_simp [(hπ₀_pos a).ne', (Real.exp_pos _).ne', hZ_pos.ne']
        rw [hdiv, Real.log_div (div_pos ha_pos (hπ₀_pos a)).ne'
          (div_pos (Real.exp_pos _) hZ_pos).ne', Real.log_div (Real.exp_ne_zero _) hZ_pos.ne',
          Real.log_exp]
        ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, hπ.row_sum s, one_mul]
  have hmul := mul_nonneg hT.le hkl_nonneg
  rw [hkl_id] at hmul
  rw [klPenalty_apply, show (∑ a : A, π₀ s a * Real.exp (q a / T)) =
    boltzmannPartition π₀ T f s from rfl]
  have halg : T * (discreteKLDiv (π s) (π₀ s) - 1 / T * ∑ a : A, π s a * q a +
      Real.log (boltzmannPartition π₀ T f s)) =
      T * discreteKLDiv (π s) (π₀ s) - (∑ a : A, π s a * q a) +
        T * Real.log (boltzmannPartition π₀ T f s) := by field_simp [hT.ne']
  linarith

/-- Equality in the Gibbs variational principle at `boltzmannPolicy π₀ T f`. -/
theorem gibbs_variational_boltzmannPolicy {π₀ : Matrix S A ℝ} (hπ₀ : IsStochasticMatrix π₀)
    {T : ℝ} (hT : 0 < T) (f : S × A → ℝ) (s : S) :
    (∑ a : A, boltzmannPolicy π₀ T f s a * f (s, a)) -
        klPenalty π₀ T (boltzmannPolicy π₀ T f) s =
      T * Real.log (boltzmannPartition π₀ T f s) := by
  have hkl := discreteKLDiv_softP_eq hπ₀ f s (1 / T)
  have hp : softP π₀ f s (1 / T) = boltzmannPolicy π₀ T f s := funext (softP_eq_policy π₀ T f s)
  rw [hp, softZ_eq_partition] at hkl
  have hm : softMean π₀ f s (1 / T) = ∑ a : A, boltzmannPolicy π₀ T f s a * f (s, a) :=
    Finset.sum_congr rfl fun a _ ↦ by rw [softP_eq_policy]
  rw [hm] at hkl
  rw [klPenalty_apply, hkl]
  field_simp [hT.ne']; ring

end SoftmaxSlice

variable {S A : Type*} [Fintype S] [Fintype A]

private lemma norm_slice_le (f : S × A → ℝ) (s : S) : ‖fun b : A ↦ f (s, b)‖ ≤ ‖f‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg f)).mpr fun b ↦ norm_le_pi_norm f (s, b)

/-- Global $\ell_1$ Lipschitz bound $\sum_a |\mathrm{Bolt}_{\pi_0}(f)(s, a) - \pi_0(s, a)| \le
2 \lVert f \rVert / T$ for all $T > 0$. -/
theorem sum_abs_boltzmannPolicy_sub_le {π₀ : Matrix S A ℝ} (hπ₀ : IsStochasticMatrix π₀)
    {T : ℝ} (hT : 0 < T) (f : S × A → ℝ) (s : S) :
    ∑ a : A, |boltzmannPolicy π₀ T f s a - π₀ s a| ≤ 2 * ‖f‖ / T :=
  ((slice_policy_bounds hπ₀ hT f s).1).trans <|
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (norm_slice_le f s) (by norm_num)) hT.le

/-- Global first-order Lipschitz bound $|\mathrm{Bolt}_{\pi_0}(f)(s, a) - \pi_0(s, a)| \le
2 \lVert f \rVert / T$ for all $T > 0$. -/
theorem abs_boltzmannPolicy_sub_le {π₀ : Matrix S A ℝ} (hπ₀ : IsStochasticMatrix π₀)
    {T : ℝ} (hT : 0 < T) (f : S × A → ℝ) (s : S) (a : A) :
    |boltzmannPolicy π₀ T f s a - π₀ s a| ≤ 2 * ‖f‖ / T :=
  (Finset.single_le_sum (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ a)).trans
    (sum_abs_boltzmannPolicy_sub_le hπ₀ hT f s)

/-- Global $\ell_1$ second-order remainder bound $\sum_a |\mathrm{Bolt}_{\pi_0}(f)(s, a) -
\pi_0(s, a)(1 + f(s, a)/T - \bar f(s)/T)| \le \lVert f \rVert^2 / T^2$ for all $T > 0$. -/
theorem sum_abs_boltzmannPolicy_firstOrder_le {π₀ : Matrix S A ℝ}
    (hπ₀ : IsStochasticMatrix π₀) {T : ℝ} (hT : 0 < T) (f : S × A → ℝ) (s : S) :
    ∑ a : A, |boltzmannPolicy π₀ T f s a -
        π₀ s a * (1 + f (s, a) / T - policyAvg π₀ f s / T)| ≤ ‖f‖ ^ 2 / T ^ 2 :=
  ((slice_policy_bounds hπ₀ hT f s).2.1).trans <|
    div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (norm_slice_le f s) 2) (sq_nonneg T)

/-- Global second-order remainder bound $|\mathrm{Bolt}_{\pi_0}(f)(s, a) -
\pi_0(s, a)(1 + f(s, a)/T - \bar f(s)/T)| \le 2 \lVert f \rVert^2 / T^2$ for all $T > 0$. -/
theorem abs_boltzmannPolicy_firstOrder_le {π₀ : Matrix S A ℝ} (hπ₀ : IsStochasticMatrix π₀)
    {T : ℝ} (hT : 0 < T) (f : S × A → ℝ) (s : S) (a : A) :
    |boltzmannPolicy π₀ T f s a -
        π₀ s a * (1 + f (s, a) / T - policyAvg π₀ f s / T)| ≤ 2 * ‖f‖ ^ 2 / T ^ 2 :=
  ((Finset.single_le_sum (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ a)).trans
    (sum_abs_boltzmannPolicy_firstOrder_le hπ₀ hT f s)).trans <|
    div_le_div_of_nonneg_right (by linarith [sq_nonneg ‖f‖]) (sq_nonneg T)

/-- Global quadratic upper bound $K(\mathrm{Bolt}_{\pi_0}(f), s) \le 2 \lVert f \rVert^2 / T$
for all $T > 0$. -/
theorem klPenalty_boltzmannPolicy_le {π₀ : Matrix S A ℝ} (hπ₀ : IsStochasticMatrix π₀)
    {T : ℝ} (hT : 0 < T) (f : S × A → ℝ) (s : S) :
    klPenalty π₀ T (boltzmannPolicy π₀ T f) s ≤ 2 * ‖f‖ ^ 2 / T := by
  refine ((slice_policy_bounds hπ₀ hT f s).2.2.1).trans ?_
  have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_slice_le f s) 2
  exact div_le_div_of_nonneg_right (by linarith [sq_nonneg ‖f‖]) hT.le

/-- Global cubic remainder bound for the state-wise KL penalty of a Boltzmann policy:
$|K(\mathrm{Bolt}_{\pi_0}(f), s) - \frac{1}{2T}\sum_a \pi_0(s, a)(f(s, a) - \bar f(s))^2| \le
\frac{8}{3} \lVert f \rVert^3 / T^2$ for all $T > 0$. -/
theorem abs_klPenalty_boltzmannPolicy_sub_le {π₀ : Matrix S A ℝ} (hπ₀ : IsStochasticMatrix π₀)
    {T : ℝ} (hT : 0 < T) (f : S × A → ℝ) (s : S) :
    |klPenalty π₀ T (boltzmannPolicy π₀ T f) s -
        (1 / (2 * T)) * ∑ a : A, π₀ s a * (f (s, a) - policyAvg π₀ f s) ^ 2| ≤
      (8 / 3) * ‖f‖ ^ 3 / T ^ 2 := by
  refine ((slice_policy_bounds hπ₀ hT f s).2.2.2).trans ?_
  have hcube := pow_le_pow_left₀ (norm_nonneg _) (norm_slice_le f s) 3
  exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg T)

/-- Global cubic remainder bound for the state-marginal expected KL penalty:
$|\sum_s \rho_S(s) K(\mathrm{Bolt}_{\pi_0}(f), s) - \frac{1}{2T}\lVert f \rVert_A^2| \le
\frac{8}{3} \lVert f \rVert^3 / T^2$ for any stationary probability distribution $\rho$ of
$P_{\pi_0}$. -/
theorem abs_expected_klPenalty_boltzmannPolicy_sub_le {P : S → A → S → ℝ}
    {π₀ : Matrix S A ℝ} (hπ₀ : IsStochasticMatrix π₀) {ρ : S × A → ℝ} (hρ : IsProbDist ρ)
    (hstat : IsStationaryMeasure (stateActionTransition P π₀) ρ)
    {T : ℝ} (hT : 0 < T) (f : S × A → ℝ) :
    |(∑ s : S, stationaryStateMarginal ρ s * klPenalty π₀ T (boltzmannPolicy π₀ T f) s) -
        (1 / (2 * T)) * advNormSq ρ π₀ f| ≤ (8 / 3) * ‖f‖ ^ 3 / T ^ 2 := by
  have hρS := isProbDist_stationaryStateMarginal hρ
  have hadv : advNormSq ρ π₀ f =
      ∑ s : S, stationaryStateMarginal ρ s *
        ∑ a : A, π₀ s a * (f (s, a) - policyAvg π₀ f s) ^ 2 := by
    rw [advNormSq_def, l2RhoNormSq_def, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by
      rw [stationaryDist_eq_marginal_mul_policy hπ₀ hstat s a, advProjDiff_def, mul_assoc]
  rw [hadv, Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc |∑ s : S, (stationaryStateMarginal ρ s * klPenalty π₀ T (boltzmannPolicy π₀ T f) s -
          (1 / (2 * T)) * (stationaryStateMarginal ρ s *
            ∑ a : A, π₀ s a * (f (s, a) - policyAvg π₀ f s) ^ 2))|
      ≤ ∑ s : S, stationaryStateMarginal ρ s * ((8 / 3) * ‖f‖ ^ 3 / T ^ 2) :=
        (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun s _ ↦ by
          have halg : stationaryStateMarginal ρ s * klPenalty π₀ T (boltzmannPolicy π₀ T f) s -
              (1 / (2 * T)) * (stationaryStateMarginal ρ s *
                ∑ a : A, π₀ s a * (f (s, a) - policyAvg π₀ f s) ^ 2) =
              stationaryStateMarginal ρ s * (klPenalty π₀ T (boltzmannPolicy π₀ T f) s -
                (1 / (2 * T)) * ∑ a : A, π₀ s a * (f (s, a) - policyAvg π₀ f s) ^ 2) := by ring
          rw [halg, abs_mul, abs_of_nonneg (hρS.nonneg s)]
          exact mul_le_mul_of_nonneg_left (abs_klPenalty_boltzmannPolicy_sub_le hπ₀ hT f s)
            (hρS.nonneg s)
    _ = (8 / 3) * ‖f‖ ^ 3 / T ^ 2 := by rw [← Finset.sum_mul, hρS.sum_eq_one, one_mul]

/-- Asymptotic expansion $\sum_s \rho_S(s) K(\mathrm{Bolt}_{\pi_0}(f), s) =
\frac{1}{2T}\lVert f \rVert_A^2 + O(1 / T^2)$ as $T \to \infty$. -/
theorem expected_klPenalty_boltzmannPolicy_isBigO {P : S → A → S → ℝ}
    {π₀ : Matrix S A ℝ} (hπ₀ : IsStochasticMatrix π₀) {ρ : S × A → ℝ} (hρ : IsProbDist ρ)
    (hstat : IsStationaryMeasure (stateActionTransition P π₀) ρ) (f : S × A → ℝ) :
    (fun T : ℝ ↦ (∑ s : S, stationaryStateMarginal ρ s *
        klPenalty π₀ T (boltzmannPolicy π₀ T f) s) -
      (1 / (2 * T)) * advNormSq ρ π₀ f) =O[atTop] (fun T : ℝ ↦ 1 / T ^ 2) :=
  isBigO_inv_sq_of_bound ((8 / 3) * ‖f‖ ^ 3) fun _ hT ↦
    abs_expected_klPenalty_boltzmannPolicy_sub_le hπ₀ hρ hstat hT f

end BoltzmannTaylorBounds

end Papers.arxiv_2502_10790
