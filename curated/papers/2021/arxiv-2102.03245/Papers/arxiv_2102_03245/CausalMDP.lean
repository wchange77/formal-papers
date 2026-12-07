module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saad Kriouile, Mohamad Assaad, "Minimizing
   the Age of Incorrect Information for Real-time Tracking of Markov Remote Sources",
   arXiv:2102.03245 (v1), https://arxiv.org/abs/2102.03245. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Control.AverageOptimality
public import Mathlib.Data.EReal.Operations
public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2102_03245.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.ProbabilityMassFunction.Monad
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Causal MDP Trajectories, Bellman Verification, and Multi-User Lagrangian Decoupling

History-dependent causal scheduling policies, finite-horizon trajectory PMFs, `EReal`-guarded
long-run average costs, Bellman optimality verification via
`PaperLib.Probability.Control.AverageOptimality`, and multi-user RMAB Lagrangian relaxation and
decoupling for Saad Kriouile and Mohamad Assaad, *Minimizing the Age of Incorrect Information for
Real-time Tracking of Markov Remote Sources* (`arXiv:2102.03245v1`), Sections III and IV-A.

## Source correspondence

* `age_belief.tex` (`arXiv:2102.03245v1`):
  * Sec. III (`\label{sec:prob_form}`, Eq. `\ref{eq:original_problem}`): `MultiCausalPolicy`,
    `IsInstantResourceFeasible`, `multiCausalTrajectoryPMF`, `multiCausalLongRunCost`.
  * Sec. IV-A (`\label{sec:lag_relax_whi_ind}`, Eqs. `\ref{eq:relaxed_problem}`,
    `\ref{eq:dual_problem}`, `\ref{eq:individual_dual_problem}`): `IsRelaxedResourceFeasible`,
    `multiCausalLongRunActive`, `multiCausalLagrangian`,
    `IsInstantResourceFeasible.isRelaxedResourceFeasible`,
    `multiCausalLagrangian_le_multiCausalLongRunCost`,
    `le_multiCausalLagrangian_of_satisfiesACOE_bdd`,
    `le_multiCausalLagrangian_of_satisfiesACOE_linear`,
    `multiCausalLagrangian_product_stationary_eq_of_satisfiesPolicyPoisson_linear`.
  * Sec. IV-B (Eq. `\ref{eq:bellman_general}`): `satisfiesACOE_neg_iff`,
    `satisfiesPolicyPoisson_neg_iff`, `le_singleCausalLongRunAvg_of_satisfiesACOE_bdd`,
    `le_singleCausalLongRunAvg_of_satisfiesACOE_linear`,
    `tendsto_singleCausalFiniteAvg_of_satisfiesPolicyPoisson_linear`, `iterate_threshold_age_le`.
-/

@[expose] public section

open Filter Finset ProbabilityTheory Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2102_03245

/-! ### 1. Causal Scheduling Policies -/

section CausalPolicies

/-- History-dependent single-user causal scheduling policy. -/
abbrev SingleCausalPolicy := ∀ t : ℕ, (Fin (t + 1) → ℕ+) → Bool

/-- History-dependent `Nu`-user causal scheduling policy. -/
abbrev MultiCausalPolicy (Nu : ℕ) :=
  ∀ t : ℕ, (Fin (t + 1) → (Fin Nu → ℕ+)) → (Fin Nu → Bool)

/-- Embedding of a stationary deterministic policy `π : ℕ+ → Bool` into `SingleCausalPolicy`. -/
def stationaryCausalPolicy (π : ℕ+ → Bool) : SingleCausalPolicy :=
  fun _ h ↦ π (h (Fin.last _))

@[simp, grind =]
lemma stationaryCausalPolicy_apply (π : ℕ+ → Bool) (t : ℕ) (h : Fin (t + 1) → ℕ+) :
    stationaryCausalPolicy π t h = π (h (Fin.last t)) := rfl

/-- Product multi-user causal policy applying `φ i` to user `i`'s marginal history. -/
def productMultiCausalPolicy {Nu : ℕ} (φ : Fin Nu → SingleCausalPolicy) : MultiCausalPolicy Nu :=
  fun t h i ↦ φ i t (fun k ↦ h k i)

@[simp, grind =]
lemma productMultiCausalPolicy_apply {Nu : ℕ} (φ : Fin Nu → SingleCausalPolicy) (t : ℕ)
    (h : Fin (t + 1) → (Fin Nu → ℕ+)) (i : Fin Nu) :
    productMultiCausalPolicy φ t h i = φ i t (fun k ↦ h k i) := rfl

/-- Instantaneous per-slot resource constraint: at most `M` active users at every slot. -/
def IsInstantResourceFeasible {Nu : ℕ} (M : ℕ) (φ : MultiCausalPolicy Nu) : Prop :=
  ∀ t h, (∑ i : Fin Nu, boolInd (φ t h i)) ≤ (M : ℝ)

@[simp, grind =]
lemma isInstantResourceFeasible_iff {Nu : ℕ} {M : ℕ} {φ : MultiCausalPolicy Nu} :
    IsInstantResourceFeasible M φ ↔ ∀ t h, (∑ i : Fin Nu, boolInd (φ t h i)) ≤ (M : ℝ) := Iff.rfl

end CausalPolicies

/-! ### 2. Finite-Support PMF Expectation Helpers and Real-Sequence Lemmas -/

section Helpers

private lemma pmf_tsum_eq_finset_sum {α : Type*} {μ : PMF α} (hμ : μ.support.Finite)
    (f : α → ℝ) : ∑' x, (μ x).toReal * f x = ∑ x ∈ hμ.toFinset, (μ x).toReal * f x := by
  refine tsum_eq_sum fun x hx ↦ ?_
  have h0 : μ x = 0 := by
    by_contra hne; exact hx (hμ.mem_toFinset.mpr ((PMF.mem_support_iff μ x).mpr hne))
  simp [h0]

private lemma pmf_tsum_toReal_eq_one {α : Type*} {μ : PMF α} (hμ : μ.support.Finite) :
    ∑' x, (μ x).toReal = 1 := by
  have hfin : ∑' x, (μ x).toReal = ∑ x ∈ hμ.toFinset, (μ x).toReal := by
    simpa only [mul_one] using pmf_tsum_eq_finset_sum hμ (fun _ ↦ 1)
  have hsum : ∑ x ∈ hμ.toFinset, μ x = 1 := by
    rw [← μ.tsum_coe]; symm
    refine tsum_eq_sum fun x hx ↦ ?_
    by_contra hne; exact hx (hμ.mem_toFinset.mpr ((PMF.mem_support_iff μ x).mpr hne))
  rw [hfin, ← ENNReal.toReal_sum fun x _ ↦ μ.apply_ne_top x, hsum, ENNReal.toReal_one]

private lemma pmf_tsum_mul_const {α : Type*} {μ : PMF α} (hμ : μ.support.Finite) (c : ℝ) :
    ∑' x, (μ x).toReal * c = c := by
  rw [tsum_mul_right, pmf_tsum_toReal_eq_one hμ, one_mul]

private lemma pmf_tsum_mono {α : Type*} {μ : PMF α} (hμ : μ.support.Finite) {f g : α → ℝ}
    (hfg : ∀ x, f x ≤ g x) : ∑' x, (μ x).toReal * f x ≤ ∑' x, (μ x).toReal * g x := by
  rw [pmf_tsum_eq_finset_sum hμ, pmf_tsum_eq_finset_sum hμ]
  exact Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hfg x) ENNReal.toReal_nonneg

private lemma pmf_tsum_nonneg {α : Type*} {μ : PMF α} (hμ : μ.support.Finite) {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) : 0 ≤ ∑' x, (μ x).toReal * f x := by
  rw [pmf_tsum_eq_finset_sum hμ]
  exact Finset.sum_nonneg fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg (hf x)

private lemma pmf_tsum_affine {α : Type*} {μ : PMF α} (hμ : μ.support.Finite) (a b : ℝ)
    (f : α → ℝ) :
    ∑' x, (μ x).toReal * (a * f x + b) = a * (∑' x, (μ x).toReal * f x) + b := by
  have hb : b = ∑ x ∈ hμ.toFinset, (μ x).toReal * b :=
    (pmf_tsum_mul_const hμ b).symm.trans (pmf_tsum_eq_finset_sum hμ _)
  rw [pmf_tsum_eq_finset_sum hμ, pmf_tsum_eq_finset_sum hμ, Finset.mul_sum]
  conv_rhs => rw [hb]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ ↦ by ring

private lemma pmf_tsum_add_sub {α : Type*} {μ : PMF α} (hμ : μ.support.Finite) (c : ℝ)
    (f g : α → ℝ) :
    ∑' x, (μ x).toReal * (c + f x - g x) =
      c + (∑' x, (μ x).toReal * f x) - ∑' x, (μ x).toReal * g x := by
  have hc : c = ∑ x ∈ hμ.toFinset, (μ x).toReal * c :=
    (pmf_tsum_mul_const hμ c).symm.trans (pmf_tsum_eq_finset_sum hμ _)
  rw [pmf_tsum_eq_finset_sum hμ, pmf_tsum_eq_finset_sum hμ, pmf_tsum_eq_finset_sum hμ]
  conv_rhs => rw [hc]
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun x _ ↦ by ring

private lemma pmf_tsum_sum {α ι : Type*} {μ : PMF α} (hμ : μ.support.Finite) (s : Finset ι)
    (f : ι → α → ℝ) :
    ∑' x, (μ x).toReal * (∑ i ∈ s, f i x) = ∑ i ∈ s, ∑' x, (μ x).toReal * f i x := by
  simp_rw [pmf_tsum_eq_finset_sum hμ, Finset.mul_sum]
  exact Finset.sum_comm

private lemma pmf_support_bind_finite {α β : Type*} {μ : PMF α} {ν : α → PMF β}
    (hμ : μ.support.Finite) (hν : ∀ x ∈ μ.support, (ν x).support.Finite) :
    (μ.bind ν).support.Finite := by
  refine (hμ.biUnion hν).subset fun y hy ↦ ?_
  obtain ⟨x, hx, hxy⟩ := (PMF.mem_support_bind_iff μ ν y).mp hy
  exact Set.mem_biUnion hx hxy

private lemma pmf_support_map_finite {α β : Type*} {μ : PMF α} (hμ : μ.support.Finite)
    (g : α → β) : (μ.map g).support.Finite := by
  refine (hμ.image g).subset fun y hy ↦ ?_
  obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff g μ y).mp hy
  exact ⟨x, hx, rfl⟩

private lemma pmf_tsum_bind_toReal {α β : Type*} {μ : PMF α} {ν : α → PMF β}
    (hμ : μ.support.Finite) (hν : ∀ x ∈ μ.support, (ν x).support.Finite) (f : β → ℝ) :
    ∑' y, (μ.bind ν y).toReal * f y = ∑' x, (μ x).toReal * ∑' y, (ν x y).toReal * f y := by
  have hbind := pmf_support_bind_finite hμ hν
  rw [pmf_tsum_eq_finset_sum hbind, pmf_tsum_eq_finset_sum hμ]
  have hpt : ∀ y ∈ hbind.toFinset,
      (μ.bind ν y).toReal * f y = ∑ x ∈ hμ.toFinset, (μ x).toReal * ((ν x y).toReal * f y) :=
    fun y _ ↦ by
      have hsum : μ.bind ν y = ∑ x ∈ hμ.toFinset, μ x * ν x y := by
        rw [PMF.bind_apply]
        refine tsum_eq_sum fun x hx ↦ ?_
        have h0 : μ x = 0 := by
          by_contra hne; exact hx (hμ.mem_toFinset.mpr ((PMF.mem_support_iff μ x).mpr hne))
        simp [h0]
      rw [hsum, ENNReal.toReal_sum fun x _ ↦ ENNReal.mul_ne_top (μ.apply_ne_top x)
        ((ν x).apply_ne_top y), Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ ↦ by rw [ENNReal.toReal_mul, mul_assoc]
  rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [← Finset.mul_sum]; congr 1; symm
  refine tsum_eq_sum fun y hy ↦ ?_
  have h0 : ν x y = 0 := by
    by_contra hne
    exact hy (hbind.mem_toFinset.mpr ((PMF.mem_support_bind_iff μ ν y).mpr
      ⟨x, hμ.mem_toFinset.mp hx, (PMF.mem_support_iff (ν x) y).mpr hne⟩))
  simp [h0]

private lemma pmf_tsum_pure_toReal {α : Type*} (a : α) (f : α → ℝ) :
    ∑' x, (PMF.pure a x).toReal * f x = f a := by
  rw [tsum_eq_single a]
  · simp
  · intro x hx; simp [PMF.pure_apply, hx]

private lemma pmf_tsum_map_toReal {α β : Type*} {μ : PMF α} (hμ : μ.support.Finite)
    (g : α → β) (f : β → ℝ) :
    ∑' y, (μ.map g y).toReal * f y = ∑' x, (μ x).toReal * f (g x) := by
  change ∑' y, (μ.bind (fun x ↦ PMF.pure (g x)) y).toReal * f y = _
  rw [pmf_tsum_bind_toReal hμ (fun _ _ ↦ by simp [Set.finite_singleton])]
  exact tsum_congr fun x ↦ by rw [pmf_tsum_pure_toReal]

private lemma slotPMF_support_finite (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (j : ℕ+) (d : Bool) :
    (slotPMF ρ hρ₀ hρ₁ j d).support.Finite := by
  refine ((Set.finite_singleton (1 : ℕ+)).union (Set.finite_singleton (j + 1))).subset fun y hy ↦ ?_
  by_contra hnot
  simp only [Set.mem_union, Set.mem_singleton_iff, not_or] at hnot
  exact (PMF.mem_support_iff _ y).mp hy (slotPMF_apply_of_ne ρ hρ₀ hρ₁ d hnot.1 hnot.2)

private lemma slotPMF_tsum_toReal (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (j : ℕ+) (d : Bool)
    (f : ℕ+ → ℝ) :
    ∑' y : ℕ+, (slotPMF ρ hρ₀ hρ₁ j d y).toReal * f y = slotExpectationOp ρ d f j := by
  rw [slotPMF_def, pmf_tsum_bind_toReal (Set.toFinite _) (fun _ _ ↦ by simp [Set.finite_singleton])]
  simp_rw [pmf_tsum_pure_toReal]
  rw [tsum_fintype, Fintype.sum_bool, channelPMF_true hρ₀ hρ₁, channelPMF_false hρ₀ hρ₁,
    ENNReal.toReal_ofReal hρ₀, ENNReal.toReal_ofReal (sub_nonneg.mpr hρ₁)]
  cases d
  · simp [slotExpectationOp_apply]; ring
  · simp [slotExpectationOp_apply]

private lemma slotPMF_support_le {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) {j y : ℕ+} {d : Bool}
    (hy : slotPMF ρ hρ₀ hρ₁ j d y ≠ 0) : (y : ℕ) ≤ (j : ℕ) + 1 := by
  by_contra hgt
  have hy1 : y ≠ 1 := fun h ↦ by subst h; simp only [PNat.val_ofNat] at hgt; omega
  have hys : y ≠ j + 1 := fun h ↦ by
    subst h; simp only [PNat.add_coe, PNat.val_ofNat] at hgt; omega
  exact hy (slotPMF_apply_of_ne ρ hρ₀ hρ₁ d hy1 hys)

private lemma mul_sub_le_sum_of_step_le {a : ℕ → ℝ} (ha₀ : ∀ t, 0 ≤ a t)
    (hstep : ∀ t, a (t + 1) ≤ a t + 1) {M T : ℕ} (hMT : M ≤ T) :
    (M : ℝ) * a T - (M : ℝ) * ((M : ℝ) + 1) / 2 ≤ ∑ t ∈ Finset.range T, a t := by
  have hshift : ∀ k t : ℕ, a (t + k) ≤ a t + (k : ℝ) := fun k ↦ by
    induction k with
    | zero => intro t; simp
    | succ k ih =>
      intro t
      have h1 := hstep (t + k); have h2 := ih t
      rw [← add_assoc]; push_cast; linarith
  have hsum_k : ∀ n : ℕ, ∑ k ∈ Finset.range n, ((k : ℝ) + 1) = (n : ℝ) * ((n : ℝ) + 1) / 2 :=
    fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  have hsub : ∑ k ∈ Finset.range M, (a T - ((k : ℝ) + 1)) ≤
      ∑ k ∈ Finset.range M, a (T - 1 - k) := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have hle := hshift (k + 1) (T - 1 - k)
    rw [show (T - 1 - k) + (k + 1) = T by omega, Nat.cast_add, Nat.cast_one] at hle
    linarith
  have hinj : ∑ k ∈ Finset.range M, a (T - 1 - k) ≤ ∑ t ∈ Finset.range T, a t := by
    have hmap : ∑ k ∈ Finset.range M, a (T - 1 - k) =
        ∑ t ∈ (Finset.range M).image (fun k ↦ T - 1 - k), a t := by
      rw [Finset.sum_image]
      intro x hx y hy hxy
      rw [Finset.mem_coe, Finset.mem_range] at hx hy; dsimp only at hxy; omega
    rw [hmap]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun t ht ↦ ?_) (fun t _ _ ↦ ha₀ t)
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ht
    rw [Finset.mem_range] at hk ⊢; omega
  have hlhs : ∑ k ∈ Finset.range M, (a T - ((k : ℝ) + 1)) =
      (M : ℝ) * a T - (M : ℝ) * ((M : ℝ) + 1) / 2 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, hsum_k]
  linarith

private lemma tendsto_div_zero_of_step_le_of_avg_le {a : ℕ → ℝ} (ha₀ : ∀ t, 0 ≤ a t)
    (hstep : ∀ t, a (t + 1) ≤ a t + 1) {K : ℝ}
    (havg : ∀ᶠ T : ℕ in atTop, (∑ t ∈ Finset.range T, a t) / (T : ℝ) ≤ K) :
    Tendsto (fun T : ℕ ↦ a T / (T : ℝ)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp havg
  let K' : ℝ := max K 0
  obtain ⟨M, hM⟩ := exists_nat_gt (max (2 * K' / ε) 1)
  have hMpos : (0 : ℝ) < (M : ℝ) := by linarith [(le_max_right _ _).trans_lt hM]
  have hKM : K' / (M : ℝ) < ε / 2 := by
    have h1 := (div_lt_iff₀ hε).mp ((le_max_left _ _).trans_lt hM)
    rw [div_lt_iff₀ hMpos]; linarith
  obtain ⟨T₁, hT₁⟩ := exists_nat_gt (((M : ℝ) + 1) / ε)
  refine ⟨max (max T₀ M) (max T₁ 1), fun T hT ↦ ?_⟩
  have hTT₀ : T₀ ≤ T := (le_max_left T₀ M).trans ((le_max_left _ _).trans hT)
  have hMT : M ≤ T := (le_max_right T₀ M).trans ((le_max_left _ _).trans hT)
  have hT₁T : T₁ ≤ T := (le_max_left T₁ 1).trans ((le_max_right _ _).trans hT)
  have hT1 : 1 ≤ T := (le_max_right T₁ 1).trans ((le_max_right _ _).trans hT)
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsum : ∑ t ∈ Finset.range T, a t ≤ K' * (T : ℝ) :=
    (div_le_iff₀ hTpos).mp ((hT₀ T hTT₀).trans (le_max_left K 0))
  have hshift := mul_sub_le_sum_of_step_le ha₀ hstep hMT
  have hdiv : a T / (T : ℝ) ≤ K' / (M : ℝ) + ((M : ℝ) + 1) / (2 * (T : ℝ)) := by
    have h1 : (M : ℝ) * a T ≤ K' * (T : ℝ) + (M : ℝ) * ((M : ℝ) + 1) / 2 := by linarith
    have h2 := div_le_div_of_nonneg_right h1 (mul_pos hMpos hTpos).le
    have hL : ((M : ℝ) * a T) / ((M : ℝ) * (T : ℝ)) = a T / (T : ℝ) := by
      field_simp [hMpos.ne', hTpos.ne']
    have hR : (K' * (T : ℝ) + (M : ℝ) * ((M : ℝ) + 1) / 2) / ((M : ℝ) * (T : ℝ)) =
        K' / (M : ℝ) + ((M : ℝ) + 1) / (2 * (T : ℝ)) := by field_simp [hMpos.ne', hTpos.ne']
    linarith
  have hMT_small : ((M : ℝ) + 1) / (2 * (T : ℝ)) < ε / 2 := by
    have h2 := (div_lt_iff₀ hε).mp (hT₁.trans_le (Nat.cast_le.mpr hT₁T))
    rw [div_lt_iff₀ (by positivity)]; linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (ha₀ T) hTpos.le)]
  linarith

private lemma tendsto_const_div_nat (c : ℝ) : Tendsto (fun T : ℕ ↦ c / (T : ℝ)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop : Tendsto (fun T : ℕ ↦ (T : ℝ)) _ _)

private lemma coe_le_limsup_of_eventually_le {a b : ℕ → ℝ} {θ : ℝ}
    (hb : Tendsto b atTop (𝓝 θ)) (hle : ∀ᶠ T in atTop, b T ≤ a T) :
    (θ : EReal) ≤ limsup (fun T : ℕ ↦ (a T : EReal)) atTop := by
  rw [← ((continuous_coe_real_ereal.tendsto θ).comp hb).limsup_eq]
  exact limsup_le_limsup (hle.mono fun _ h ↦ EReal.coe_le_coe_iff.mpr h)

private lemma limsup_add_coe_ereal (u : ℕ → EReal) (c : ℝ) :
    limsup (fun T : ℕ ↦ u T + (c : EReal)) atTop = limsup u atTop + (c : EReal) := by
  change limsup (u + fun _ : ℕ ↦ (c : EReal)) atTop = limsup u atTop + (c : EReal)
  refine le_antisymm ?_ ?_
  · simpa only [limsup_const] using
      EReal.limsup_add_le (u := u) (v := fun _ : ℕ ↦ (c : EReal)) (f := atTop)
        (.inr (by simp)) (.inr (by simp))
  · simpa only [liminf_const] using
      EReal.le_limsup_add (u := u) (v := fun _ : ℕ ↦ (c : EReal)) (f := atTop)

private lemma eventually_le_of_limsup_lt_top {a : ℕ → ℝ}
    (hfin : limsup (fun T : ℕ ↦ (a T : EReal)) atTop < ⊤) :
    ∃ L : ℝ, ∀ᶠ T : ℕ in atTop, a T ≤ L := by
  let L : ℝ := max (limsup (fun T : ℕ ↦ (a T : EReal)) atTop).toReal 0 + 1
  have hlt : limsup (fun T : ℕ ↦ (a T : EReal)) atTop < (L : EReal) := by
    cases hx : limsup (fun T : ℕ ↦ (a T : EReal)) atTop using EReal.rec with
    | bot => exact EReal.bot_lt_coe L
    | top => exact absurd hx hfin.ne
    | coe r =>
      rw [EReal.coe_lt_coe_iff]; simp only [L, hx, EReal.toReal_coe]; linarith [le_max_left r 0]
  exact ⟨L, (eventually_lt_of_limsup_lt hlt).mono fun _ h ↦ (EReal.coe_lt_coe_iff.mp h).le⟩

private lemma slotExpectationOp_age_le {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (d : Bool) (j : ℕ+) :
    slotExpectationOp ρ d (fun k : ℕ+ ↦ (k : ℝ)) j ≤ (j : ℝ) + 1 := by
  cases d
  · simp [slotExpectationOp_apply, PNat.add_coe]
  · simp only [slotExpectationOp_apply, ↓reduceIte, PNat.val_ofNat, Nat.cast_one, PNat.add_coe,
      Nat.cast_add]
    have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
    nlinarith

end Helpers

/-! ### 3. Single-User Finite-Horizon Trajectory PMF and Expectation -/

section SingleUserTrajectory

variable (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)

/-- Exact finite-horizon trajectory PMF on `Fin (T + 1) → ℕ+` generated by `φ` from `j₀`. -/
noncomputable def singleCausalTrajectoryPMF (φ : SingleCausalPolicy) (j₀ : ℕ+) :
    ∀ T : ℕ, PMF (Fin (T + 1) → ℕ+)
  | 0 => PMF.pure (fun _ ↦ j₀)
  | T + 1 =>
    (singleCausalTrajectoryPMF φ j₀ T).bind fun w ↦
      (slotPMF ρ hρ₀ hρ₁ (w (Fin.last T)) (φ T w)).map (Fin.snoc w)

@[simp]
lemma singleCausalTrajectoryPMF_zero (φ : SingleCausalPolicy) (j₀ : ℕ+) :
    singleCausalTrajectoryPMF ρ hρ₀ hρ₁ φ j₀ 0 = PMF.pure (fun _ ↦ j₀) := rfl

lemma singleCausalTrajectoryPMF_succ (φ : SingleCausalPolicy) (j₀ : ℕ+) (T : ℕ) :
    singleCausalTrajectoryPMF ρ hρ₀ hρ₁ φ j₀ (T + 1) =
      (singleCausalTrajectoryPMF ρ hρ₀ hρ₁ φ j₀ T).bind fun w ↦
        (slotPMF ρ hρ₀ hρ₁ (w (Fin.last T)) (φ T w)).map (Fin.snoc w) := rfl

/-- Finite support of `singleCausalTrajectoryPMF` at every horizon `T`. -/
theorem singleCausalTrajectoryPMF_support_finite (φ : SingleCausalPolicy) (j₀ : ℕ+) (T : ℕ) :
    (singleCausalTrajectoryPMF ρ hρ₀ hρ₁ φ j₀ T).support.Finite := by
  induction T with
  | zero => simp [Set.finite_singleton]
  | succ T ih =>
    rw [singleCausalTrajectoryPMF_succ]
    exact pmf_support_bind_finite ih fun _ _ ↦
      pmf_support_map_finite (slotPMF_support_finite ρ hρ₀ hρ₁ _ _) _

/-- Pointwise path-growth and unit-step increment bounds on the support of
`singleCausalTrajectoryPMF`. -/
theorem singleCausalTrajectoryPMF_bound (φ : SingleCausalPolicy) (j₀ : ℕ+) (T : ℕ)
    {w : Fin (T + 1) → ℕ+} (hw : singleCausalTrajectoryPMF ρ hρ₀ hρ₁ φ j₀ T w ≠ 0) :
    (∀ t : Fin (T + 1), (w t : ℕ) ≤ (j₀ : ℕ) + t.1) ∧
      (∀ s : Fin T, (w s.succ : ℕ) ≤ (w s.castSucc : ℕ) + 1) := by
  induction T with
  | zero =>
    rw [singleCausalTrajectoryPMF_zero] at hw
    have hweq : w = fun _ ↦ j₀ := by
      by_contra hne; exact hw (by simp [PMF.pure_apply, hne])
    subst hweq
    exact ⟨fun _ ↦ by simp, fun s ↦ s.elim0⟩
  | succ T ih =>
    have hmem := (PMF.mem_support_iff _ w).mpr hw
    rw [singleCausalTrajectoryPMF_succ, PMF.mem_support_bind_iff] at hmem
    obtain ⟨w₀, hw₀, hmap⟩ := hmem
    rw [PMF.mem_support_map_iff] at hmap
    obtain ⟨y, hy, rfl⟩ := hmap
    have ⟨hbound, hstep⟩ := ih ((PMF.mem_support_iff _ w₀).mp hw₀)
    have hyle := slotPMF_support_le hρ₀ hρ₁ ((PMF.mem_support_iff _ y).mp hy)
    refine ⟨fun t ↦ Fin.lastCases ?_ (fun k ↦ ?_) t, fun s ↦ Fin.lastCases ?_ (fun k ↦ ?_) s⟩
    · simp only [Fin.snoc_last, Fin.val_last]
      have hlast := hbound (Fin.last T); simp only [Fin.val_last] at hlast; omega
    · simp only [Fin.snoc_castSucc, Fin.val_castSucc]; exact hbound k
    · rw [show (Fin.last T).succ = Fin.last (T + 1) from Fin.ext rfl, Fin.snoc_last,
        Fin.snoc_castSucc]
      exact hyle
    · rw [show k.castSucc.succ = k.succ.castSucc from Fin.ext rfl, Fin.snoc_castSucc,
        Fin.snoc_castSucc]
      exact hstep k

/-- Expected value of `g (X_t) (d_t)` at slot `t` under causal policy `φ` starting from `j₀`. -/
noncomputable def singleCausalStepExpected (g : ℕ+ → Bool → ℝ) (φ : SingleCausalPolicy)
    (j₀ : ℕ+) (t : ℕ) : ℝ :=
  ∑' w : Fin (t + 1) → ℕ+,
    (singleCausalTrajectoryPMF ρ hρ₀ hρ₁ φ j₀ t w).toReal * g (w (Fin.last t)) (φ t w)

lemma singleCausalStepExpected_def (g : ℕ+ → Bool → ℝ) (φ : SingleCausalPolicy) (j₀ : ℕ+) (t : ℕ) :
    singleCausalStepExpected ρ hρ₀ hρ₁ g φ j₀ t =
      ∑' w : Fin (t + 1) → ℕ+,
        (singleCausalTrajectoryPMF ρ hρ₀ hρ₁ φ j₀ t w).toReal * g (w (Fin.last t)) (φ t w) := rfl

@[simp]
lemma singleCausalStepExpected_zero (g : ℕ+ → Bool → ℝ) (φ : SingleCausalPolicy) (j₀ : ℕ+) :
    singleCausalStepExpected ρ hρ₀ hρ₁ g φ j₀ 0 = g j₀ (φ 0 (fun _ ↦ j₀)) := by
  rw [singleCausalStepExpected_def, singleCausalTrajectoryPMF_zero, pmf_tsum_pure_toReal]

/-- Finite-horizon Cesàro average cost `(1/T) ∑_{t<T} E^φ[cost(X_t) + W d_t]`. -/
noncomputable def singleCausalFiniteAvg (cost : ℕ+ → ℝ) (W : ℝ) (φ : SingleCausalPolicy)
    (j₀ : ℕ+) (T : ℕ) : ℝ :=
  (∑ t ∈ Finset.range T,
    singleCausalStepExpected ρ hρ₀ hρ₁ (fun j d ↦ cost j + W * boolInd d) φ j₀ t) / (T : ℝ)

/-- `EReal`-guarded long-run average cost `limsup_{T→∞} singleCausalFiniteAvg`. -/
noncomputable def singleCausalLongRunAvg (cost : ℕ+ → ℝ) (W : ℝ) (φ : SingleCausalPolicy)
    (j₀ : ℕ+) : EReal :=
  limsup (fun T : ℕ ↦ (singleCausalFiniteAvg ρ hρ₀ hρ₁ cost W φ j₀ T : EReal)) atTop

/-- One-step expectation tower identity for state-only observables under a causal policy. -/
theorem singleCausalStepExpected_succ_state (f : ℕ+ → ℝ) (φ : SingleCausalPolicy) (j₀ : ℕ+)
    (t : ℕ) :
    singleCausalStepExpected ρ hρ₀ hρ₁ (fun j _ ↦ f j) φ j₀ (t + 1) =
      ∑' w : Fin (t + 1) → ℕ+,
        (singleCausalTrajectoryPMF ρ hρ₀ hρ₁ φ j₀ t w).toReal *
          slotExpectationOp ρ (φ t w) f (w (Fin.last t)) := by
  rw [singleCausalStepExpected_def, singleCausalTrajectoryPMF_succ,
    pmf_tsum_bind_toReal (singleCausalTrajectoryPMF_support_finite ρ hρ₀ hρ₁ φ j₀ t)
      (fun _ _ ↦ pmf_support_map_finite (slotPMF_support_finite ρ hρ₀ hρ₁ _ _) _)]
  refine tsum_congr fun w ↦ ?_
  rw [pmf_tsum_map_toReal (slotPMF_support_finite ρ hρ₀ hρ₁ _ _)]
  simp only [Fin.snoc_last, slotPMF_tsum_toReal]

/-- Under a stationary causal policy, state expectations agree with iterates of
`policyTransitionOp (slotExpectationOp ρ) π`. -/
theorem singleCausalStepExpected_stationary (f : ℕ+ → ℝ) (π : ℕ+ → Bool) (j₀ : ℕ+) (t : ℕ) :
    singleCausalStepExpected ρ hρ₀ hρ₁ (fun j _ ↦ f j) (stationaryCausalPolicy π) j₀ t =
      ((policyTransitionOp (slotExpectationOp ρ) π)^[t] f) j₀ := by
  induction t generalizing f with
  | zero => simp
  | succ t ih =>
    rw [singleCausalStepExpected_succ_state, Function.iterate_succ_apply]
    simpa only [singleCausalStepExpected_def, stationaryCausalPolicy_apply,
      policyTransitionOp_apply] using ih (policyTransitionOp (slotExpectationOp ρ) π f)

/-- Stationary agreement for general state-action observables `g : ℕ+ → Bool → ℝ`. -/
theorem singleCausalStepExpected_stationary_action (g : ℕ+ → Bool → ℝ) (π : ℕ+ → Bool) (j₀ : ℕ+)
    (t : ℕ) :
    singleCausalStepExpected ρ hρ₀ hρ₁ g (stationaryCausalPolicy π) j₀ t =
      ((policyTransitionOp (slotExpectationOp ρ) π)^[t] (fun j ↦ g j (π j))) j₀ := by
  simpa only [singleCausalStepExpected_def, stationaryCausalPolicy_apply] using
    singleCausalStepExpected_stationary ρ hρ₀ hρ₁ (fun j ↦ g j (π j)) π j₀ t

private lemma singleCausalStepExpected_age_step_le (φ : SingleCausalPolicy) (j₀ : ℕ+) (t : ℕ) :
    singleCausalStepExpected ρ hρ₀ hρ₁ (fun j _ ↦ (j : ℝ)) φ j₀ (t + 1) ≤
      singleCausalStepExpected ρ hρ₀ hρ₁ (fun j _ ↦ (j : ℝ)) φ j₀ t + 1 := by
  have hfin := singleCausalTrajectoryPMF_support_finite ρ hρ₀ hρ₁ φ j₀ t
  rw [singleCausalStepExpected_succ_state]
  calc
    _ ≤ ∑' w, (singleCausalTrajectoryPMF ρ hρ₀ hρ₁ φ j₀ t w).toReal *
        (1 * (w (Fin.last t) : ℝ) + 1) :=
      pmf_tsum_mono hfin fun w ↦ by
        simpa only [one_mul] using slotExpectationOp_age_le hρ₀ (φ t w) (w (Fin.last t))
    _ = singleCausalStepExpected ρ hρ₀ hρ₁ (fun j _ ↦ (j : ℝ)) φ j₀ t + 1 := by
      rw [pmf_tsum_affine hfin 1 1, one_mul, singleCausalStepExpected_def]

/-- State-shift lower bound relating expected age at horizon `T` to cumulative expected age. -/
theorem mul_singleCausalStepExpected_age_le_sum (φ : SingleCausalPolicy) (j₀ : ℕ+)
    {M T : ℕ} (hMT : M ≤ T) :
    (M : ℝ) * singleCausalStepExpected ρ hρ₀ hρ₁ (fun j _ ↦ (j : ℝ)) φ j₀ T -
        ((M : ℝ) * ((M : ℝ) + 1) / 2) ≤
      ∑ t ∈ Finset.range T,
        singleCausalStepExpected ρ hρ₀ hρ₁ (fun j _ ↦ (j : ℝ)) φ j₀ t :=
  mul_sub_le_sum_of_step_le
    (a := fun t ↦ singleCausalStepExpected ρ hρ₀ hρ₁ (fun j _ ↦ (j : ℝ)) φ j₀ t)
    (fun t ↦ pmf_tsum_nonneg (singleCausalTrajectoryPMF_support_finite ρ hρ₀ hρ₁ φ j₀ t)
      fun _ ↦ Nat.cast_nonneg _)
    (singleCausalStepExpected_age_step_le ρ hρ₀ hρ₁ φ j₀) hMT

/-- Whenever the `EReal` long-run average cost is finite (`< ⊤`) and age is linearly controlled
by `cost`, expected age divided by `T` vanishes as `T → ∞`. -/
theorem tendsto_div_of_limsup_age_finite {cost : ℕ+ → ℝ} {W c₀ c₁ : ℝ} (hW : 0 ≤ W) (hc₀ : 0 < c₀)
    (hage : ∀ j : ℕ+, (j : ℝ) ≤ c₀ * cost j + c₁) (φ : SingleCausalPolicy) (j₀ : ℕ+)
    (hfin : singleCausalLongRunAvg ρ hρ₀ hρ₁ cost W φ j₀ < ⊤) :
    Tendsto (fun T : ℕ ↦
        singleCausalStepExpected ρ hρ₀ hρ₁ (fun j _ ↦ (j : ℝ)) φ j₀ T / (T : ℝ))
      atTop (𝓝 0) := by
  obtain ⟨L, hL⟩ := eventually_le_of_limsup_lt_top hfin
  have hpt : ∀ t : ℕ, singleCausalStepExpected ρ hρ₀ hρ₁ (fun j _ ↦ (j : ℝ)) φ j₀ t ≤
      c₀ * singleCausalStepExpected ρ hρ₀ hρ₁ (fun j d ↦ cost j + W * boolInd d) φ j₀ t + c₁ :=
    fun t ↦ by
      have ht := singleCausalTrajectoryPMF_support_finite ρ hρ₀ hρ₁ φ j₀ t
      rw [singleCausalStepExpected_def, singleCausalStepExpected_def, ← pmf_tsum_affine ht c₀ c₁]
      exact pmf_tsum_mono ht fun w ↦ by
        have h1 := hage (w (Fin.last t))
        have h2 : 0 ≤ W * boolInd (φ t w) := mul_nonneg hW (boolInd_nonneg _)
        nlinarith
  refine tendsto_div_zero_of_step_le_of_avg_le
    (fun t ↦ pmf_tsum_nonneg (singleCausalTrajectoryPMF_support_finite ρ hρ₀ hρ₁ φ j₀ t)
      fun _ ↦ Nat.cast_nonneg _)
    (singleCausalStepExpected_age_step_le ρ hρ₀ hρ₁ φ j₀) (K := c₀ * L + c₁) ?_
  filter_upwards [hL, eventually_ge_atTop 1] with T hLT hT1
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsum : ∑ t ∈ Finset.range T,
        singleCausalStepExpected ρ hρ₀ hρ₁ (fun j _ ↦ (j : ℝ)) φ j₀ t ≤
      c₀ * (∑ t ∈ Finset.range T,
        singleCausalStepExpected ρ hρ₀ hρ₁ (fun j d ↦ cost j + W * boolInd d) φ j₀ t) +
        (T : ℝ) * c₁ := by
    calc
      _ ≤ ∑ t ∈ Finset.range T, (c₀ * singleCausalStepExpected ρ hρ₀ hρ₁
            (fun j d ↦ cost j + W * boolInd d) φ j₀ t + c₁) :=
          Finset.sum_le_sum fun t _ ↦ hpt t
      _ = _ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul]
  have hdiv := div_le_div_of_nonneg_right hsum hTpos.le
  have hEq : (c₀ * (∑ t ∈ Finset.range T, singleCausalStepExpected ρ hρ₀ hρ₁
        (fun j d ↦ cost j + W * boolInd d) φ j₀ t) + (T : ℝ) * c₁) / (T : ℝ) =
      c₀ * singleCausalFiniteAvg ρ hρ₀ hρ₁ cost W φ j₀ T + c₁ := by
    rw [singleCausalFiniteAvg]; field_simp [hTpos.ne']
  nlinarith

end SingleUserTrajectory

/-! ### 4. Bellman Verification and `AverageOptimality` Bridge -/

section BellmanVerification

/-- Equivalence between `ProbabilityTheory.SatisfiesACOE` on negated costs/values and the
minimization average-cost Bellman equation. -/
theorem satisfiesACOE_neg_iff (ρ : ℝ) (cost : ℕ+ → ℝ) (W θ : ℝ) (V : ℕ+ → ℝ) :
    SatisfiesACOE (fun j _ ↦ -cost j) (fun _ d ↦ boolInd d) (slotExpectationOp ρ) W (-θ)
        (fun j ↦ -V j) ↔
      ∀ j : ℕ+, θ + V j =
        min (cost j + slotExpectationOp ρ false V j)
          (cost j + W + slotExpectationOp ρ true V j) := by
  rw [satisfiesACOE_iff]
  refine forall_congr' fun j ↦ ?_
  rw [averageBellmanOp_bool_apply, averageQValue_apply, averageQValue_apply]
  have hneg : ∀ d : Bool, slotExpectationOp ρ d (fun k ↦ -V k) j = -slotExpectationOp ρ d V j :=
    fun d ↦ by change slotExpectationOp ρ d (-V) j = _; rw [map_neg, Pi.neg_apply]
  rw [hneg false, hneg true, boolInd_false, boolInd_true, mul_zero, sub_zero, mul_one]
  set a := cost j + slotExpectationOp ρ false V j
  set b := cost j + W + slotExpectationOp ρ true V j
  have hL : -cost j + -slotExpectationOp ρ false V j = -a := by simp [a]; ring
  have hR : -cost j - W + -slotExpectationOp ρ true V j = -b := by simp [b]; ring
  rw [hL, hR]
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab, max_eq_left (neg_le_neg hab)]; constructor <;> intro h <;> linarith
  · rw [min_eq_right hba, max_eq_right (neg_le_neg hba)]; constructor <;> intro h <;> linarith

/-- Equivalence between `ProbabilityTheory.SatisfiesPolicyPoisson` on negated costs/values and the
minimization policy Poisson equation. -/
theorem satisfiesPolicyPoisson_neg_iff (ρ : ℝ) (cost : ℕ+ → ℝ) (W : ℝ) (π : ℕ+ → Bool)
    (θ : ℝ) (V : ℕ+ → ℝ) :
    SatisfiesPolicyPoisson (fun j _ ↦ -cost j) (fun _ d ↦ boolInd d) (slotExpectationOp ρ) W π
        (-θ) (fun j ↦ -V j) ↔
      ∀ j : ℕ+, θ + V j =
        cost j + W * boolInd (π j) + slotExpectationOp ρ (π j) V j := by
  rw [satisfiesPolicyPoisson_iff]
  refine forall_congr' fun j ↦ ?_
  rw [averageQValue_apply]
  have hneg : slotExpectationOp ρ (π j) (fun k ↦ -V k) j = -slotExpectationOp ρ (π j) V j := by
    change slotExpectationOp ρ (π j) (-V) j = _; rw [map_neg, Pi.neg_apply]
  rw [hneg]; constructor <;> intro h <;> linarith

/-- Equivalence for `ProbabilityTheory.IsCanonicalPolicy` on negated costs and relative values. -/
theorem isCanonicalPolicy_neg_iff (ρ : ℝ) (cost : ℕ+ → ℝ) (W θ : ℝ) (V : ℕ+ → ℝ)
    (π : ℕ+ → Bool) :
    IsCanonicalPolicy (fun j _ ↦ -cost j) (fun _ d ↦ boolInd d) (slotExpectationOp ρ) W (-θ)
        (fun j ↦ -V j) π ↔
      (∀ j : ℕ+, θ + V j =
        min (cost j + slotExpectationOp ρ false V j)
          (cost j + W + slotExpectationOp ρ true V j)) ∧
      (∀ j : ℕ+, θ + V j =
        cost j + W * boolInd (π j) + slotExpectationOp ρ (π j) V j) := by
  rw [isCanonicalPolicy_iff, satisfiesACOE_neg_iff, satisfiesPolicyPoisson_neg_iff]

private lemma bellman_ineq_of_satisfiesACOE {ρ : ℝ} {cost : ℕ+ → ℝ} {W θ : ℝ} {V : ℕ+ → ℝ}
    (hACOE : SatisfiesACOE (fun j _ ↦ -cost j) (fun _ d ↦ boolInd d) (slotExpectationOp ρ) W
      (-θ) (fun j ↦ -V j)) (j : ℕ+) (d : Bool) :
    θ + V j - slotExpectationOp ρ d V j ≤ cost j + W * boolInd d := by
  have hj := (satisfiesACOE_neg_iff ρ cost W θ V).mp hACOE j
  cases d
  · have := hj ▸ min_le_left (cost j + slotExpectationOp ρ false V j)
      (cost j + W + slotExpectationOp ρ true V j)
    simp only [boolInd_false, mul_zero, add_zero]; linarith
  · have := hj ▸ min_le_right (cost j + slotExpectationOp ρ false V j)
      (cost j + W + slotExpectationOp ρ true V j)
    simp only [boolInd_true, mul_one]; linarith

/-- Finite-horizon telescoping lower bound under `SatisfiesACOE` for an arbitrary causal policy. -/
theorem singleCausal_sum_ge_of_satisfiesACOE (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    {cost : ℕ+ → ℝ} {W θ : ℝ} {V : ℕ+ → ℝ}
    (hACOE : SatisfiesACOE (fun j _ ↦ -cost j) (fun _ d ↦ boolInd d) (slotExpectationOp ρ) W
      (-θ) (fun j ↦ -V j)) (φ : SingleCausalPolicy) (j₀ : ℕ+) (T : ℕ) :
    (T : ℝ) * θ + V j₀ - singleCausalStepExpected ρ hρ₀ hρ₁ (fun j _ ↦ V j) φ j₀ T ≤
      ∑ t ∈ Finset.range T,
        singleCausalStepExpected ρ hρ₀ hρ₁ (fun j d ↦ cost j + W * boolInd d) φ j₀ t := by
  induction T with
  | zero => simp
  | succ T ih =>
    have hfin := singleCausalTrajectoryPMF_support_finite ρ hρ₀ hρ₁ φ j₀ T
    have hstep : θ + singleCausalStepExpected ρ hρ₀ hρ₁ (fun j _ ↦ V j) φ j₀ T -
          singleCausalStepExpected ρ hρ₀ hρ₁ (fun j _ ↦ V j) φ j₀ (T + 1) ≤
        singleCausalStepExpected ρ hρ₀ hρ₁ (fun j d ↦ cost j + W * boolInd d) φ j₀ T := by
      rw [singleCausalStepExpected_succ_state, singleCausalStepExpected_def,
        singleCausalStepExpected_def, ← pmf_tsum_add_sub hfin θ]
      exact pmf_tsum_mono hfin fun w ↦
        bellman_ineq_of_satisfiesACOE hACOE (w (Fin.last T)) (φ T w)
    rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]; linarith

/-- Single-user causal verification theorem for a bounded relative value function `|V j| ≤ B`. -/
theorem le_singleCausalLongRunAvg_of_satisfiesACOE_bdd (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    {cost : ℕ+ → ℝ} {W θ B : ℝ} {V : ℕ+ → ℝ}
    (hACOE : SatisfiesACOE (fun j _ ↦ -cost j) (fun _ d ↦ boolInd d) (slotExpectationOp ρ) W
      (-θ) (fun j ↦ -V j)) (hB : ∀ j, |V j| ≤ B) (φ : SingleCausalPolicy) (j₀ : ℕ+) :
    (θ : EReal) ≤ singleCausalLongRunAvg ρ hρ₀ hρ₁ cost W φ j₀ := by
  refine coe_le_limsup_of_eventually_le
    (by simpa only [add_zero] using tendsto_const_nhds.add (tendsto_const_div_nat (V j₀ - B))) ?_
  filter_upwards [eventually_ge_atTop 1] with T hT1
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfin := singleCausalTrajectoryPMF_support_finite ρ hρ₀ hρ₁ φ j₀ T
  have hVT : singleCausalStepExpected ρ hρ₀ hρ₁ (fun j _ ↦ V j) φ j₀ T ≤ B :=
    (pmf_tsum_mono hfin fun w ↦ (le_abs_self _).trans (hB _)).trans_eq (pmf_tsum_mul_const hfin B)
  have hsum := singleCausal_sum_ge_of_satisfiesACOE ρ hρ₀ hρ₁ hACOE φ j₀ T
  rw [singleCausalFiniteAvg, le_div_iff₀ hTpos]
  have hmul : (θ + (V j₀ - B) / (T : ℝ)) * (T : ℝ) = (T : ℝ) * θ + V j₀ - B := by
    field_simp [hTpos.ne']; ring
  linarith

/-- Single-user causal verification theorem for a linearly growing relative value function
`V j ≤ C₁ * j + C₀` when age is linearly controlled by `cost`. -/
theorem le_singleCausalLongRunAvg_of_satisfiesACOE_linear (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    {cost : ℕ+ → ℝ} {W θ c₀ c₁ C₁ C₀ : ℝ} {V : ℕ+ → ℝ}
    (hACOE : SatisfiesACOE (fun j _ ↦ -cost j) (fun _ d ↦ boolInd d) (slotExpectationOp ρ) W
      (-θ) (fun j ↦ -V j)) (hW : 0 ≤ W) (hc₀ : 0 < c₀)
    (hage : ∀ j : ℕ+, (j : ℝ) ≤ c₀ * cost j + c₁) (hV : ∀ j : ℕ+, V j ≤ C₁ * (j : ℝ) + C₀)
    (φ : SingleCausalPolicy) (j₀ : ℕ+) :
    (θ : EReal) ≤ singleCausalLongRunAvg ρ hρ₀ hρ₁ cost W φ j₀ := by
  by_cases htop : singleCausalLongRunAvg ρ hρ₀ hρ₁ cost W φ j₀ = ⊤
  · rw [htop]; exact le_top
  · have hage_lim := tendsto_div_of_limsup_age_finite ρ hρ₀ hρ₁ hW hc₀ hage φ j₀
      (lt_top_iff_ne_top.mpr htop)
    let C₁' : ℝ := max C₁ 0
    have hlim : Tendsto (fun T : ℕ ↦
        θ + (V j₀ - C₀) / (T : ℝ) -
          C₁' * (singleCausalStepExpected ρ hρ₀ hρ₁ (fun j _ ↦ (j : ℝ)) φ j₀ T / (T : ℝ)))
        atTop (𝓝 θ) := by
      simpa only [add_zero, sub_zero, mul_zero] using
        (tendsto_const_nhds.add (tendsto_const_div_nat (V j₀ - C₀))).sub (hage_lim.const_mul C₁')
    refine coe_le_limsup_of_eventually_le hlim ?_
    filter_upwards [eventually_ge_atTop 1] with T hT1
    have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
    have hfin := singleCausalTrajectoryPMF_support_finite ρ hρ₀ hρ₁ φ j₀ T
    have hVT : singleCausalStepExpected ρ hρ₀ hρ₁ (fun j _ ↦ V j) φ j₀ T ≤
        C₁' * singleCausalStepExpected ρ hρ₀ hρ₁ (fun j _ ↦ (j : ℝ)) φ j₀ T + C₀ := by
      rw [singleCausalStepExpected_def, singleCausalStepExpected_def, ← pmf_tsum_affine hfin C₁' C₀]
      exact pmf_tsum_mono hfin fun w ↦ (hV _).trans <| by
        linarith [mul_le_mul_of_nonneg_right (le_max_left C₁ 0)
          (Nat.cast_nonneg (w (Fin.last T) : ℕ) : (0 : ℝ) ≤ (w (Fin.last T) : ℝ))]
    have hsum := singleCausal_sum_ge_of_satisfiesACOE ρ hρ₀ hρ₁ hACOE φ j₀ T
    rw [singleCausalFiniteAvg, le_div_iff₀ hTpos]
    have hmul : (θ + (V j₀ - C₀) / (T : ℝ) -
          C₁' * (singleCausalStepExpected ρ hρ₀ hρ₁ (fun j _ ↦ (j : ℝ)) φ j₀ T / (T : ℝ))) *
          (T : ℝ) =
        (T : ℝ) * θ + V j₀ -
          (C₁' * singleCausalStepExpected ρ hρ₀ hρ₁ (fun j _ ↦ (j : ℝ)) φ j₀ T + C₀) := by
      field_simp [hTpos.ne']; ring
    linarith

/-- Cesàro average-cost convergence of a stationary policy solving the policy Poisson equation
with linearly growing `|V j| ≤ C₁ * j + C₀` and sublinear expected age. -/
theorem tendsto_singleCausalFiniteAvg_of_satisfiesPolicyPoisson_linear (ρ : ℝ) (hρ₀ : 0 ≤ ρ)
    (hρ₁ : ρ ≤ 1) {cost : ℕ+ → ℝ} {W θ C₁ C₀ : ℝ} {V : ℕ+ → ℝ} {π : ℕ+ → Bool}
    (hPoiss : SatisfiesPolicyPoisson (fun j _ ↦ -cost j) (fun _ d ↦ boolInd d)
      (slotExpectationOp ρ) W π (-θ) (fun j ↦ -V j))
    (hV : ∀ j : ℕ+, |V j| ≤ C₁ * (j : ℝ) + C₀) (j₀ : ℕ+)
    (hage : Tendsto (fun T : ℕ ↦
        ((policyTransitionOp (slotExpectationOp ρ) π)^[T] (fun j ↦ (j : ℝ))) j₀ / (T : ℝ))
      atTop (𝓝 0)) :
    Tendsto (singleCausalFiniteAvg ρ hρ₀ hρ₁ cost W (stationaryCausalPolicy π) j₀)
      atTop (𝓝 θ) := by
  let P := policyTransitionOp (slotExpectationOp ρ) π
  have hK : ∀ d : Bool, IsMarkovExpectationOp (slotExpectationOp ρ d) :=
    fun d ↦ isMarkovExpectationOp_slotExpectationOp hρ₀ hρ₁ d
  have hP : IsMarkovExpectationOp P := IsMarkovExpectationOp.policyTransitionOp hK π
  have htele : ∀ T : ℕ,
      ∑ t ∈ Finset.range T,
          singleCausalStepExpected ρ hρ₀ hρ₁ (fun j d ↦ cost j + W * boolInd d)
            (stationaryCausalPolicy π) j₀ t =
        (T : ℝ) * θ + V j₀ - (P^[T] V) j₀ := fun T ↦ by
    have hneg := sum_iterate_policyTransitionOp_of_satisfiesPolicyPoisson hK hPoiss T j₀
    have hfun : (fun y ↦ netReward (fun j _ ↦ -cost j) (fun _ d ↦ boolInd d) W y (π y)) =
        -(fun y ↦ cost y + W * boolInd (π y)) := by ext y; simp [netReward_apply]; ring
    have hsum_neg : ∑ t ∈ Finset.range T,
          (P^[t] (fun y ↦ netReward (fun j _ ↦ -cost j) (fun _ d ↦ boolInd d) W y (π y))) j₀ =
        -∑ t ∈ Finset.range T, (P^[t] (fun y ↦ cost y + W * boolInd (π y))) j₀ := by
      rw [hfun, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [← FunLike.coe_pow_eq_iterate, map_neg, Pi.neg_apply, FunLike.coe_pow_eq_iterate]
    have hV_neg : (P^[T] (fun y ↦ -V y)) j₀ = -(P^[T] V) j₀ := by
      change (P^[T] (-V)) j₀ = _
      rw [← FunLike.coe_pow_eq_iterate, map_neg, Pi.neg_apply, FunLike.coe_pow_eq_iterate]
    rw [Finset.sum_congr rfl fun t _ ↦ singleCausalStepExpected_stationary_action ρ hρ₀ hρ₁
      (fun j d ↦ cost j + W * boolInd d) π j₀ t]
    change ∑ t ∈ Finset.range T,
        (P^[t] (fun y ↦ netReward (fun j _ ↦ -cost j) (fun _ d ↦ boolInd d) W y (π y))) j₀ =
      (T : ℝ) * (-θ) + (-V j₀) - (P^[T] (fun y ↦ -V y)) j₀ at hneg
    rw [hsum_neg, hV_neg] at hneg; linarith
  have hPV : ∀ T : ℕ, |(P^[T] V) j₀| ≤ C₁ * (P^[T] (fun j ↦ (j : ℝ))) j₀ + C₀ := fun T ↦ by
    have hlin : (P^[T] (fun j ↦ C₁ * (j : ℝ) + C₀)) j₀ =
        C₁ * (P^[T] (fun j ↦ (j : ℝ))) j₀ + C₀ := by
      change (P^[T] (C₁ • (fun j : ℕ+ ↦ (j : ℝ)) + fun _ ↦ C₀)) j₀ = _
      rw [← FunLike.coe_pow_eq_iterate, map_add, map_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, FunLike.coe_pow_eq_iterate, hP.iterate_map_const C₀ T]
    have hhi := (hP.iterate_mono T (fun j ↦ (abs_le.mp (hV j)).2) j₀).trans_eq hlin
    have hlo : -(C₁ * (P^[T] (fun j ↦ (j : ℝ))) j₀ + C₀) ≤ (P^[T] V) j₀ := by
      have h1 := hP.iterate_mono T (fun j ↦ (abs_le.mp (hV j)).1) j₀
      change (P^[T] (-(fun j : ℕ+ ↦ C₁ * (j : ℝ) + C₀))) j₀ ≤ _ at h1
      rw [← FunLike.coe_pow_eq_iterate, map_neg, Pi.neg_apply, FunLike.coe_pow_eq_iterate,
        hlin] at h1
      exact h1
    exact abs_le.mpr ⟨hlo, hhi⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (by simpa only [add_zero, mul_zero] using
      (tendsto_const_div_nat (|V j₀| + C₀)).add (hage.const_mul C₁))
  filter_upwards [eventually_ge_atTop 1] with T hT1
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [Real.norm_eq_abs, singleCausalFiniteAvg, htele T]
  have hsub : ((T : ℝ) * θ + V j₀ - (P^[T] V) j₀) / (T : ℝ) - θ =
      (V j₀ - (P^[T] V) j₀) / (T : ℝ) := by field_simp [hTpos.ne']; ring
  rw [hsub, abs_div, abs_of_pos hTpos]
  have hnum : |V j₀ - (P^[T] V) j₀| ≤ |V j₀| + (C₁ * (P^[T] (fun j ↦ (j : ℝ))) j₀ + C₀) :=
    (abs_sub _ _).trans (add_le_add le_rfl (hPV T))
  calc
    |V j₀ - (P^[T] V) j₀| / (T : ℝ)
      ≤ (|V j₀| + (C₁ * (P^[T] (fun j ↦ (j : ℝ))) j₀ + C₀)) / (T : ℝ) :=
        div_le_div_of_nonneg_right hnum hTpos.le
    _ = (|V j₀| + C₀) / (T : ℝ) + C₁ * ((P^[T] (fun j ↦ (j : ℝ))) j₀ / (T : ℝ)) := by
        field_simp [hTpos.ne']; ring

/-- Corollary: `singleCausalLongRunAvg` equals `(θ : EReal)` under the linear policy Poisson
conditions. -/
theorem singleCausalLongRunAvg_stationary_eq_of_satisfiesPolicyPoisson_linear (ρ : ℝ) (hρ₀ : 0 ≤ ρ)
    (hρ₁ : ρ ≤ 1) {cost : ℕ+ → ℝ} {W θ C₁ C₀ : ℝ} {V : ℕ+ → ℝ} {π : ℕ+ → Bool}
    (hPoiss : SatisfiesPolicyPoisson (fun j _ ↦ -cost j) (fun _ d ↦ boolInd d)
      (slotExpectationOp ρ) W π (-θ) (fun j ↦ -V j))
    (hV : ∀ j : ℕ+, |V j| ≤ C₁ * (j : ℝ) + C₀) (j₀ : ℕ+)
    (hage : Tendsto (fun T : ℕ ↦
        ((policyTransitionOp (slotExpectationOp ρ) π)^[T] (fun j ↦ (j : ℝ))) j₀ / (T : ℝ))
      atTop (𝓝 0)) :
    singleCausalLongRunAvg ρ hρ₀ hρ₁ cost W (stationaryCausalPolicy π) j₀ = (θ : EReal) :=
  ((continuous_coe_real_ereal.tendsto θ).comp
    (tendsto_singleCausalFiniteAvg_of_satisfiesPolicyPoisson_linear ρ hρ₀ hρ₁ hPoiss hV j₀
      hage)).limsup_eq

/-- Geometric Foster–Lyapunov age bound under any increasing threshold policy `thresholdPolicy n`
for `0 < ρ ≤ 1`. -/
theorem iterate_threshold_age_le {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1) (n j₀ : ℕ+) (t : ℕ) :
    ((policyTransitionOp (slotExpectationOp ρ) (thresholdPolicy n))^[t] (fun j ↦ (j : ℝ))) j₀ ≤
      (1 - ρ) ^ t * (j₀ : ℝ) + ((n : ℝ) * ρ + 1) / ρ := by
  let P := policyTransitionOp (slotExpectationOp ρ) (thresholdPolicy n)
  have hP : IsMarkovExpectationOp P := IsMarkovExpectationOp.policyTransitionOp
    (fun d ↦ isMarkovExpectationOp_slotExpectationOp hρ₀.le hρ₁ d) _
  let C : ℝ := (n : ℝ) * ρ + 1
  have h1ρ : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ₁
  have hstep : ∀ j : ℕ+, P (fun k ↦ (k : ℝ)) j ≤ (1 - ρ) * (j : ℝ) + C := fun j ↦ by
    simp only [P, policyTransitionOp_apply, slotExpectationOp_apply, C]
    by_cases hnj : n ≤ j
    · rw [thresholdPolicy_of_le hnj]
      simp only [↓reduceIte, PNat.val_ofNat, Nat.cast_one, PNat.add_coe, Nat.cast_add]
      nlinarith [mul_nonneg (Nat.cast_nonneg (n : ℕ)) hρ₀.le]
    · rw [thresholdPolicy_of_lt (lt_of_not_ge hnj)]
      simp only [Bool.false_eq_true, ↓reduceIte, PNat.add_coe, PNat.val_ofNat, Nat.cast_add,
        Nat.cast_one]
      have hjn : (j : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_of_lt (lt_of_not_ge hnj))
      nlinarith
  have hiter : ∀ k : ℕ, ∀ j : ℕ+,
      (P^[k] (fun m ↦ (m : ℝ))) j ≤ (1 - ρ) ^ k * (j : ℝ) + (1 - (1 - ρ) ^ k) * (C / ρ) :=
    fun k ↦ by
      induction k with
      | zero => intro j; simp
      | succ k ih =>
        intro j
        rw [Function.iterate_succ_apply']
        have hmono := hP.mono ih j
        change P (P^[k] (fun m ↦ (m : ℝ))) j ≤
          P ((1 - ρ) ^ k • (fun m : ℕ+ ↦ (m : ℝ)) + fun _ ↦ (1 - (1 - ρ) ^ k) * (C / ρ)) j at hmono
        rw [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hP.map_const] at hmono
        have hpow : 0 ≤ (1 - ρ) ^ k := pow_nonneg h1ρ k
        have hle := hstep j
        calc
          _ ≤ (1 - ρ) ^ k * ((1 - ρ) * (j : ℝ) + C) + (1 - (1 - ρ) ^ k) * (C / ρ) := by nlinarith
          _ = (1 - ρ) ^ (k + 1) * (j : ℝ) + (1 - (1 - ρ) ^ (k + 1)) * (C / ρ) := by
              rw [pow_succ']; field_simp [hρ₀.ne']; ring
  have h1 := hiter t j₀
  have hpow : 0 ≤ (1 - ρ) ^ t := pow_nonneg h1ρ t
  have hdiv : 0 ≤ C / ρ := div_nonneg (by positivity) hρ₀.le
  nlinarith

/-- Expected age under `thresholdPolicy n` grows sublinearly (`E[X_T] / T → 0`). -/
theorem tendsto_iterate_threshold_age_div {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1) (n j₀ : ℕ+) :
    Tendsto (fun T : ℕ ↦
        ((policyTransitionOp (slotExpectationOp ρ) (thresholdPolicy n))^[T]
          (fun j ↦ (j : ℝ))) j₀ / (T : ℝ))
      atTop (𝓝 0) := by
  let P := policyTransitionOp (slotExpectationOp ρ) (thresholdPolicy n)
  have hP : IsMarkovExpectationOp P := IsMarkovExpectationOp.policyTransitionOp
    (fun d ↦ isMarkovExpectationOp_slotExpectationOp hρ₀.le hρ₁ d) _
  refine squeeze_zero' (Eventually.of_forall fun T ↦ div_nonneg
    (hP.iterate_nonneg T (fun _ ↦ Nat.cast_nonneg _) j₀) (Nat.cast_nonneg _)) ?_
    (tendsto_const_div_nat ((j₀ : ℝ) + ((n : ℝ) * ρ + 1) / ρ))
  filter_upwards [eventually_ge_atTop 1] with T _
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hle := iterate_threshold_age_le hρ₀ hρ₁ n j₀ T
  have hpow : (1 - ρ) ^ T ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hρ₁) (by linarith)
  have hj0 : (0 : ℝ) ≤ (j₀ : ℝ) := Nat.cast_nonneg _
  nlinarith

end BellmanVerification

/-! ### 5. Multi-User RMAB, Relaxed Problem, Weak Duality, and Decoupling -/

section MultiUserRMAB

/-- Joint one-slot transition PMF for `Nu` independent users built by recursion via `Fin.cons`. -/
noncomputable def multiSlotPMF :
    ∀ {Nu : ℕ} (ρ : Fin Nu → ℝ), (∀ i, 0 ≤ ρ i) → (∀ i, ρ i ≤ 1) →
      (Fin Nu → ℕ+) → (Fin Nu → Bool) → PMF (Fin Nu → ℕ+)
  | 0, _, _, _, _, _ => PMF.pure Fin.elim0
  | _ + 1, ρ, hρ₀, hρ₁, j, d =>
    (slotPMF (ρ 0) (hρ₀ 0) (hρ₁ 0) (j 0) (d 0)).bind fun y₀ ↦
      (multiSlotPMF (fun i ↦ ρ i.succ) (fun i ↦ hρ₀ i.succ) (fun i ↦ hρ₁ i.succ)
        (fun i ↦ j i.succ) (fun i ↦ d i.succ)).map (Fin.cons (α := fun _ ↦ ℕ+) y₀)

/-- Finite support of `multiSlotPMF`. -/
theorem multiSlotPMF_support_finite :
    ∀ {Nu : ℕ} (ρ : Fin Nu → ℝ) (hρ₀ : ∀ i, 0 ≤ ρ i) (hρ₁ : ∀ i, ρ i ≤ 1)
      (j : Fin Nu → ℕ+) (d : Fin Nu → Bool),
      (multiSlotPMF ρ hρ₀ hρ₁ j d).support.Finite
  | 0, _, _, _, _, _ => by simp [multiSlotPMF, Set.finite_singleton]
  | _ + 1, ρ, hρ₀, hρ₁, j, d => by
    rw [multiSlotPMF]
    exact pmf_support_bind_finite (slotPMF_support_finite (ρ 0) (hρ₀ 0) (hρ₁ 0) (j 0) (d 0))
      fun _ _ ↦ pmf_support_map_finite (multiSlotPMF_support_finite _ _ _ _ _) _

/-- Marginal distribution of user `i`'s next state under `multiSlotPMF` is `slotPMF (ρ i)`. -/
theorem multiSlotPMF_map_coord :
    ∀ {Nu : ℕ} (ρ : Fin Nu → ℝ) (hρ₀ : ∀ i, 0 ≤ ρ i) (hρ₁ : ∀ i, ρ i ≤ 1)
      (j : Fin Nu → ℕ+) (d : Fin Nu → Bool) (i : Fin Nu),
      (multiSlotPMF ρ hρ₀ hρ₁ j d).map (fun y ↦ y i) =
        slotPMF (ρ i) (hρ₀ i) (hρ₁ i) (j i) (d i)
  | 0, _, _, _, _, _, i => i.elim0
  | n + 1, ρ, hρ₀, hρ₁, j, d, i => by
    rw [multiSlotPMF, PMF.map_bind]
    refine Fin.cases ?_ (fun k ↦ ?_) i
    · have hcongr : (fun y₀ ↦ ((multiSlotPMF (fun i ↦ ρ i.succ) (fun i ↦ hρ₀ i.succ)
            (fun i ↦ hρ₁ i.succ) (fun i ↦ j i.succ) (fun i ↦ d i.succ)).map
            (Fin.cons (α := fun _ ↦ ℕ+) y₀)).map (fun y ↦ y 0)) = PMF.pure := by
        funext y₀; rw [PMF.map_comp]
        have hconst : (fun y : Fin (n + 1) → ℕ+ ↦ y 0) ∘ Fin.cons (α := fun _ ↦ ℕ+) y₀ =
            Function.const (Fin n → ℕ+) y₀ := by funext _; simp
        rw [hconst, PMF.map_const]
      rw [hcongr, PMF.bind_pure]
    · have hcongr : (fun y₀ ↦ ((multiSlotPMF (fun i ↦ ρ i.succ) (fun i ↦ hρ₀ i.succ)
            (fun i ↦ hρ₁ i.succ) (fun i ↦ j i.succ) (fun i ↦ d i.succ)).map
            (Fin.cons (α := fun _ ↦ ℕ+) y₀)).map (fun y ↦ y k.succ)) =
          fun _ ↦ slotPMF (ρ k.succ) (hρ₀ k.succ) (hρ₁ k.succ) (j k.succ) (d k.succ) := by
        funext y₀; rw [PMF.map_comp]
        simpa only [Function.comp_def, Fin.cons_succ] using
          multiSlotPMF_map_coord (fun i ↦ ρ i.succ) (fun i ↦ hρ₀ i.succ) (fun i ↦ hρ₁ i.succ)
            (fun i ↦ j i.succ) (fun i ↦ d i.succ) k
      rw [hcongr, PMF.bind_const]

variable {Nu : ℕ} (ρ : Fin Nu → ℝ) (hρ₀ : ∀ i, 0 ≤ ρ i) (hρ₁ : ∀ i, ρ i ≤ 1)

/-- Coordinate one-step expectation identity for `multiSlotPMF`. -/
theorem multiSlotPMF_tsum_coord (j : Fin Nu → ℕ+) (d : Fin Nu → Bool) (i : Fin Nu) (f : ℕ+ → ℝ) :
    ∑' y : Fin Nu → ℕ+, (multiSlotPMF ρ hρ₀ hρ₁ j d y).toReal * f (y i) =
      slotExpectationOp (ρ i) (d i) f (j i) := by
  rw [← pmf_tsum_map_toReal (multiSlotPMF_support_finite ρ hρ₀ hρ₁ j d) (fun y ↦ y i) f,
    multiSlotPMF_map_coord, slotPMF_tsum_toReal]

/-- Multi-user finite-horizon trajectory PMF under a joint causal policy `φ`. -/
noncomputable def multiCausalTrajectoryPMF (φ : MultiCausalPolicy Nu) (j₀ : Fin Nu → ℕ+) :
    ∀ T : ℕ, PMF (Fin (T + 1) → (Fin Nu → ℕ+))
  | 0 => PMF.pure (fun _ ↦ j₀)
  | T + 1 =>
    (multiCausalTrajectoryPMF φ j₀ T).bind fun w ↦
      (multiSlotPMF ρ hρ₀ hρ₁ (w (Fin.last T)) (φ T w)).map
        (Fin.snoc (α := fun _ ↦ Fin Nu → ℕ+) w)

@[simp]
lemma multiCausalTrajectoryPMF_zero (φ : MultiCausalPolicy Nu) (j₀ : Fin Nu → ℕ+) :
    multiCausalTrajectoryPMF ρ hρ₀ hρ₁ φ j₀ 0 = PMF.pure (fun _ ↦ j₀) := rfl

lemma multiCausalTrajectoryPMF_succ (φ : MultiCausalPolicy Nu) (j₀ : Fin Nu → ℕ+) (T : ℕ) :
    multiCausalTrajectoryPMF ρ hρ₀ hρ₁ φ j₀ (T + 1) =
      (multiCausalTrajectoryPMF ρ hρ₀ hρ₁ φ j₀ T).bind fun w ↦
        (multiSlotPMF ρ hρ₀ hρ₁ (w (Fin.last T)) (φ T w)).map
          (Fin.snoc (α := fun _ ↦ Fin Nu → ℕ+) w) := rfl

/-- Finite support of `multiCausalTrajectoryPMF` at every horizon `T`. -/
theorem multiCausalTrajectoryPMF_support_finite (φ : MultiCausalPolicy Nu) (j₀ : Fin Nu → ℕ+)
    (T : ℕ) : (multiCausalTrajectoryPMF ρ hρ₀ hρ₁ φ j₀ T).support.Finite := by
  induction T with
  | zero => simp [Set.finite_singleton]
  | succ T ih =>
    rw [multiCausalTrajectoryPMF_succ]
    exact pmf_support_bind_finite ih fun _ _ ↦
      pmf_support_map_finite (multiSlotPMF_support_finite ρ hρ₀ hρ₁ _ _) _

/-- Marginal trajectory law of user `i` under `productMultiCausalPolicy φ` equals
`singleCausalTrajectoryPMF (φ i)`. -/
theorem multiCausalTrajectoryPMF_map_coord (φ : Fin Nu → SingleCausalPolicy) (j₀ : Fin Nu → ℕ+)
    (i : Fin Nu) (T : ℕ) :
    (multiCausalTrajectoryPMF ρ hρ₀ hρ₁ (productMultiCausalPolicy φ) j₀ T).map
        (fun w k ↦ w k i) =
      singleCausalTrajectoryPMF (ρ i) (hρ₀ i) (hρ₁ i) (φ i) (j₀ i) T := by
  induction T with
  | zero => simp [PMF.map]
  | succ T ih =>
    rw [multiCausalTrajectoryPMF_succ, singleCausalTrajectoryPMF_succ, PMF.map_bind, ← ih,
      PMF.bind_map]
    refine congr_arg _ (funext fun w ↦ ?_)
    rw [PMF.map_comp]
    have hsnoc : ((fun w' : Fin (T + 2) → Fin Nu → ℕ+ ↦ fun k ↦ w' k i) ∘
          Fin.snoc (α := fun _ ↦ Fin Nu → ℕ+) w) =
        (Fin.snoc (α := fun _ ↦ ℕ+) (fun k : Fin (T + 1) ↦ w k i)) ∘
          (fun y : Fin Nu → ℕ+ ↦ y i) := by
      funext y k; refine Fin.lastCases ?_ (fun m ↦ ?_) k <;> simp
    rw [hsnoc, ← PMF.map_comp, multiSlotPMF_map_coord]; rfl

/-- Expected value of a joint state-action observable `g` at slot `t` under `MultiCausalPolicy`. -/
noncomputable def multiCausalStepExpected (g : (Fin Nu → ℕ+) → (Fin Nu → Bool) → ℝ)
    (φ : MultiCausalPolicy Nu) (j₀ : Fin Nu → ℕ+) (t : ℕ) : ℝ :=
  ∑' w : Fin (t + 1) → (Fin Nu → ℕ+),
    (multiCausalTrajectoryPMF ρ hρ₀ hρ₁ φ j₀ t w).toReal * g (w (Fin.last t)) (φ t w)

lemma multiCausalStepExpected_def (g : (Fin Nu → ℕ+) → (Fin Nu → Bool) → ℝ)
    (φ : MultiCausalPolicy Nu) (j₀ : Fin Nu → ℕ+) (t : ℕ) :
    multiCausalStepExpected ρ hρ₀ hρ₁ g φ j₀ t =
      ∑' w : Fin (t + 1) → (Fin Nu → ℕ+),
        (multiCausalTrajectoryPMF ρ hρ₀ hρ₁ φ j₀ t w).toReal * g (w (Fin.last t)) (φ t w) := rfl

@[simp]
lemma multiCausalStepExpected_zero (g : (Fin Nu → ℕ+) → (Fin Nu → Bool) → ℝ)
    (φ : MultiCausalPolicy Nu) (j₀ : Fin Nu → ℕ+) :
    multiCausalStepExpected ρ hρ₀ hρ₁ g φ j₀ 0 = g j₀ (φ 0 (fun _ ↦ j₀)) := by
  rw [multiCausalStepExpected_def, multiCausalTrajectoryPMF_zero, pmf_tsum_pure_toReal]

/-- One-step coordinate expectation tower identity for a multi-user causal policy. -/
theorem multiCausalStepExpected_succ_coord (i : Fin Nu) (f : ℕ+ → ℝ) (φ : MultiCausalPolicy Nu)
    (j₀ : Fin Nu → ℕ+) (t : ℕ) :
    multiCausalStepExpected ρ hρ₀ hρ₁ (fun j _ ↦ f (j i)) φ j₀ (t + 1) =
      ∑' w : Fin (t + 1) → (Fin Nu → ℕ+),
        (multiCausalTrajectoryPMF ρ hρ₀ hρ₁ φ j₀ t w).toReal *
          slotExpectationOp (ρ i) (φ t w i) f (w (Fin.last t) i) := by
  rw [multiCausalStepExpected_def, multiCausalTrajectoryPMF_succ,
    pmf_tsum_bind_toReal (multiCausalTrajectoryPMF_support_finite ρ hρ₀ hρ₁ φ j₀ t)
      (fun _ _ ↦ pmf_support_map_finite (multiSlotPMF_support_finite ρ hρ₀ hρ₁ _ _) _)]
  refine tsum_congr fun w ↦ ?_
  rw [pmf_tsum_map_toReal (multiSlotPMF_support_finite ρ hρ₀ hρ₁ _ _)]
  simp only [Fin.snoc_last, multiSlotPMF_tsum_coord]

/-- Under a product causal policy, user `i`'s marginal step expectation equals its single-user step
expectation. -/
theorem multiCausalStepExpected_product_coord (i : Fin Nu) (g : ℕ+ → Bool → ℝ)
    (φ : Fin Nu → SingleCausalPolicy) (j₀ : Fin Nu → ℕ+) (t : ℕ) :
    multiCausalStepExpected ρ hρ₀ hρ₁ (fun j d ↦ g (j i) (d i)) (productMultiCausalPolicy φ)
        j₀ t =
      singleCausalStepExpected (ρ i) (hρ₀ i) (hρ₁ i) g (φ i) (j₀ i) t := by
  rw [singleCausalStepExpected_def, ← multiCausalTrajectoryPMF_map_coord ρ hρ₀ hρ₁ φ j₀ i t,
    pmf_tsum_map_toReal (multiCausalTrajectoryPMF_support_finite ρ hρ₀ hρ₁ _ j₀ t)]
  rfl

/-- Finite-horizon multi-user average penalty cost `(1/T) ∑_{t<T} E^φ[∑_i cost_i(X_{i,t})]`. -/
noncomputable def multiCausalFiniteCost (cost : Fin Nu → ℕ+ → ℝ) (φ : MultiCausalPolicy Nu)
    (j₀ : Fin Nu → ℕ+) (T : ℕ) : ℝ :=
  (∑ t ∈ Finset.range T,
    multiCausalStepExpected ρ hρ₀ hρ₁ (fun j _ ↦ ∑ i : Fin Nu, cost i (j i)) φ j₀ t) / (T : ℝ)

/-- Finite-horizon multi-user average active resource usage. -/
noncomputable def multiCausalFiniteActive (φ : MultiCausalPolicy Nu) (j₀ : Fin Nu → ℕ+)
    (T : ℕ) : ℝ :=
  (∑ t ∈ Finset.range T,
    multiCausalStepExpected ρ hρ₀ hρ₁ (fun _ d ↦ ∑ i : Fin Nu, boolInd (d i)) φ j₀ t) / (T : ℝ)

/-- Finite-horizon multi-user Lagrangian
`(1/T) ∑_{t<T} E^φ[∑_i (cost_i(X_{i,t}) + W d_{i,t})] - W M`. -/
noncomputable def multiCausalFiniteLagrangian (cost : Fin Nu → ℕ+ → ℝ) (W : ℝ) (M : ℕ)
    (φ : MultiCausalPolicy Nu) (j₀ : Fin Nu → ℕ+) (T : ℕ) : ℝ :=
  (∑ t ∈ Finset.range T,
    multiCausalStepExpected ρ hρ₀ hρ₁
      (fun j d ↦ ∑ i : Fin Nu, (cost i (j i) + W * boolInd (d i))) φ j₀ t) / (T : ℝ) -
    W * (M : ℝ)

/-- Algebraic splitting of the finite-horizon Lagrangian into finite cost and active usage. -/
theorem multiCausalFiniteLagrangian_eq (cost : Fin Nu → ℕ+ → ℝ) (W : ℝ) (M : ℕ)
    (φ : MultiCausalPolicy Nu) (j₀ : Fin Nu → ℕ+) (T : ℕ) :
    multiCausalFiniteLagrangian ρ hρ₀ hρ₁ cost W M φ j₀ T =
      multiCausalFiniteCost ρ hρ₀ hρ₁ cost φ j₀ T +
        W * multiCausalFiniteActive ρ hρ₀ hρ₁ φ j₀ T - W * (M : ℝ) := by
  have hstep : ∀ t : ℕ,
      multiCausalStepExpected ρ hρ₀ hρ₁
          (fun j d ↦ ∑ i : Fin Nu, (cost i (j i) + W * boolInd (d i))) φ j₀ t =
        multiCausalStepExpected ρ hρ₀ hρ₁ (fun j _ ↦ ∑ i : Fin Nu, cost i (j i)) φ j₀ t +
          W * multiCausalStepExpected ρ hρ₀ hρ₁ (fun _ d ↦ ∑ i : Fin Nu, boolInd (d i)) φ j₀ t :=
    fun t ↦ by
      have hfin := multiCausalTrajectoryPMF_support_finite ρ hρ₀ hρ₁ φ j₀ t
      simp only [multiCausalStepExpected_def, pmf_tsum_eq_finset_sum hfin]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  rw [multiCausalFiniteLagrangian, multiCausalFiniteCost, multiCausalFiniteActive]
  simp_rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum]; ring

/-- `EReal`-guarded long-run average multi-user penalty cost. -/
noncomputable def multiCausalLongRunCost (cost : Fin Nu → ℕ+ → ℝ) (φ : MultiCausalPolicy Nu)
    (j₀ : Fin Nu → ℕ+) : EReal :=
  limsup (fun T : ℕ ↦ (multiCausalFiniteCost ρ hρ₀ hρ₁ cost φ j₀ T : EReal)) atTop

/-- `EReal`-guarded long-run average multi-user active resource usage. -/
noncomputable def multiCausalLongRunActive (φ : MultiCausalPolicy Nu) (j₀ : Fin Nu → ℕ+) : EReal :=
  limsup (fun T : ℕ ↦ (multiCausalFiniteActive ρ hρ₀ hρ₁ φ j₀ T : EReal)) atTop

/-- `EReal`-guarded multi-user Lagrangian `f(W, φ)` for multiplier `W` and budget `M`. -/
noncomputable def multiCausalLagrangian (cost : Fin Nu → ℕ+ → ℝ) (W : ℝ) (M : ℕ)
    (φ : MultiCausalPolicy Nu) (j₀ : Fin Nu → ℕ+) : EReal :=
  limsup (fun T : ℕ ↦ (multiCausalFiniteLagrangian ρ hρ₀ hρ₁ cost W M φ j₀ T : EReal)) atTop

/-- Relaxed average resource constraint: long-run average active users do not exceed `M`. -/
def IsRelaxedResourceFeasible (M : ℕ) (φ : MultiCausalPolicy Nu) (j₀ : Fin Nu → ℕ+) : Prop :=
  multiCausalLongRunActive ρ hρ₀ hρ₁ φ j₀ ≤ ((M : ℝ) : EReal)

@[simp, grind =]
lemma isRelaxedResourceFeasible_iff {M : ℕ} {φ : MultiCausalPolicy Nu} {j₀ : Fin Nu → ℕ+} :
    IsRelaxedResourceFeasible ρ hρ₀ hρ₁ M φ j₀ ↔
      multiCausalLongRunActive ρ hρ₀ hρ₁ φ j₀ ≤ ((M : ℝ) : EReal) := Iff.rfl

private lemma multiCausalFiniteActive_nonneg (φ : MultiCausalPolicy Nu) (j₀ : Fin Nu → ℕ+)
    (T : ℕ) : 0 ≤ multiCausalFiniteActive ρ hρ₀ hρ₁ φ j₀ T :=
  div_nonneg (Finset.sum_nonneg fun t _ ↦ pmf_tsum_nonneg
    (multiCausalTrajectoryPMF_support_finite ρ hρ₀ hρ₁ φ j₀ t)
    fun _ ↦ Finset.sum_nonneg fun _ _ ↦ boolInd_nonneg _) (Nat.cast_nonneg _)

/-- Instantaneous per-slot feasibility implies relaxed average-resource feasibility. -/
theorem IsInstantResourceFeasible.isRelaxedResourceFeasible {M : ℕ} {φ : MultiCausalPolicy Nu}
    (hfeas : IsInstantResourceFeasible M φ) (j₀ : Fin Nu → ℕ+) :
    IsRelaxedResourceFeasible ρ hρ₀ hρ₁ M φ j₀ := by
  rw [isRelaxedResourceFeasible_iff, multiCausalLongRunActive]
  refine (limsup_le_limsup (v := fun _ : ℕ ↦ ((M : ℝ) : EReal)) ?_).trans_eq (limsup_const _)
  filter_upwards [eventually_ge_atTop 1] with T hT1
  rw [EReal.coe_le_coe_iff, multiCausalFiniteActive, div_le_iff₀ (Nat.cast_pos.mpr (by omega))]
  calc
    _ ≤ ∑ _t ∈ Finset.range T, (M : ℝ) := Finset.sum_le_sum fun t _ ↦
        (pmf_tsum_mono (multiCausalTrajectoryPMF_support_finite ρ hρ₀ hρ₁ φ j₀ t)
          fun w ↦ hfeas t w).trans_eq
          (pmf_tsum_mul_const (multiCausalTrajectoryPMF_support_finite ρ hρ₀ hρ₁ φ j₀ t) (M : ℝ))
    _ = (M : ℝ) * (T : ℝ) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]

/-- Lagrangian weak duality: for `0 ≤ W` and any relaxed-feasible multi-user causal policy `φ`,
the Lagrangian lower-bounds the long-run average penalty cost. -/
theorem multiCausalLagrangian_le_multiCausalLongRunCost (cost : Fin Nu → ℕ+ → ℝ) {W : ℝ}
    (hW : 0 ≤ W) {M : ℕ} {φ : MultiCausalPolicy Nu} {j₀ : Fin Nu → ℕ+}
    (hfeas : IsRelaxedResourceFeasible ρ hρ₀ hρ₁ M φ j₀) :
    multiCausalLagrangian ρ hρ₀ hρ₁ cost W M φ j₀ ≤
      multiCausalLongRunCost ρ hρ₀ hρ₁ cost φ j₀ := by
  let u : ℕ → EReal := fun T ↦ (multiCausalFiniteCost ρ hρ₀ hρ₁ cost φ j₀ T : EReal)
  let v : ℕ → EReal := fun T ↦
    ((W * multiCausalFiniteActive ρ hρ₀ hρ₁ φ j₀ T - W * (M : ℝ) : ℝ) : EReal)
  have hsplit : (fun T : ℕ ↦ (multiCausalFiniteLagrangian ρ hρ₀ hρ₁ cost W M φ j₀ T : EReal)) =
      u + v := by
    funext T; simp only [Pi.add_apply, u, v, ← EReal.coe_add, multiCausalFiniteLagrangian_eq]
    congr 1; ring
  have hact_ge0 : (0 : EReal) ≤ multiCausalLongRunActive ρ hρ₀ hρ₁ φ j₀ :=
    (limsup_const (0 : EReal)).symm.trans_le <| limsup_le_limsup <| Eventually.of_forall fun T ↦
      EReal.coe_le_coe_iff.mpr (multiCausalFiniteActive_nonneg ρ hρ₀ hρ₁ φ j₀ T)
  have hv_eq : limsup v atTop =
      (W : EReal) * multiCausalLongRunActive ρ hρ₀ hρ₁ φ j₀ + ((-(W * (M : ℝ)) : ℝ) : EReal) := by
    have hv_rew : v = fun T ↦ (W : EReal) * (multiCausalFiniteActive ρ hρ₀ hρ₁ φ j₀ T : EReal) +
        ((-(W * (M : ℝ)) : ℝ) : EReal) := by
      funext T; simp only [v, ← EReal.coe_mul, ← EReal.coe_add, sub_eq_add_neg]
    rw [hv_rew, limsup_add_coe_ereal,
      EReal.limsup_const_mul_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr hW) (EReal.coe_ne_top W)]
    rfl
  have hv_le0 : limsup v atTop ≤ 0 := by
    rw [hv_eq]
    have hmul : (W : EReal) * multiCausalLongRunActive ρ hρ₀ hρ₁ φ j₀ ≤
        ((W * (M : ℝ) : ℝ) : EReal) := by
      rw [EReal.coe_mul]; exact mul_le_mul_of_nonneg_left hfeas (EReal.coe_nonneg.mpr hW)
    exact (add_le_add hmul le_rfl).trans_eq
      (by rw [← EReal.coe_add, add_neg_cancel, EReal.coe_zero])
  have hv_ge : ((-(W * (M : ℝ)) : ℝ) : EReal) ≤ limsup v atTop := by
    rw [hv_eq]
    simpa only [zero_add] using add_le_add (mul_nonneg (EReal.coe_nonneg.mpr hW) hact_ge0) le_rfl
  rw [multiCausalLagrangian, multiCausalLongRunCost, hsplit]
  exact (EReal.limsup_add_le (.inr (hv_le0.trans_lt (EReal.coe_lt_top 0)).ne)
    (.inr ((EReal.bot_lt_coe _).trans_le hv_ge).ne')).trans
    (by simpa only [add_zero] using add_le_add le_rfl hv_le0)

/-- Complementary upper bound: for `0 ≤ W`, the long-run penalty cost never exceeds the
Lagrangian plus `W * M`. -/
theorem multiCausalLongRunCost_le_multiCausalLagrangian_add (cost : Fin Nu → ℕ+ → ℝ) {W : ℝ}
    (hW : 0 ≤ W) (M : ℕ) (φ : MultiCausalPolicy Nu) (j₀ : Fin Nu → ℕ+) :
    multiCausalLongRunCost ρ hρ₀ hρ₁ cost φ j₀ ≤
      multiCausalLagrangian ρ hρ₀ hρ₁ cost W M φ j₀ + ((W * (M : ℝ) : ℝ) : EReal) := by
  rw [multiCausalLongRunCost, multiCausalLagrangian, ← limsup_add_coe_ereal]
  refine limsup_le_limsup (Eventually.of_forall fun T ↦ ?_)
  rw [← EReal.coe_add, EReal.coe_le_coe_iff, multiCausalFiniteLagrangian_eq]
  linarith [mul_nonneg hW (multiCausalFiniteActive_nonneg ρ hρ₀ hρ₁ φ j₀ T)]

private lemma multiCausal_total_sum_ge_of_satisfiesACOE {cost : Fin Nu → ℕ+ → ℝ} {W : ℝ}
    {θ : Fin Nu → ℝ} {V : Fin Nu → ℕ+ → ℝ}
    (hACOE : ∀ i, SatisfiesACOE (fun j _ ↦ -cost i j) (fun _ d ↦ boolInd d)
      (slotExpectationOp (ρ i)) W (-θ i) (fun j ↦ -V i j))
    (φ : MultiCausalPolicy Nu) (j₀ : Fin Nu → ℕ+) (T : ℕ) :
    (T : ℝ) * (∑ i : Fin Nu, θ i) + (∑ i : Fin Nu, V i (j₀ i)) -
        (∑ i : Fin Nu, multiCausalStepExpected ρ hρ₀ hρ₁ (fun j _ ↦ V i (j i)) φ j₀ T) ≤
      ∑ t ∈ Finset.range T, multiCausalStepExpected ρ hρ₀ hρ₁
        (fun j d ↦ ∑ i : Fin Nu, (cost i (j i) + W * boolInd (d i))) φ j₀ t := by
  have hcoord : ∀ i : Fin Nu, (T : ℝ) * θ i + V i (j₀ i) -
        multiCausalStepExpected ρ hρ₀ hρ₁ (fun j _ ↦ V i (j i)) φ j₀ T ≤
      ∑ t ∈ Finset.range T,
        multiCausalStepExpected ρ hρ₀ hρ₁ (fun j d ↦ cost i (j i) + W * boolInd (d i)) φ j₀ t :=
    fun i ↦ by
      induction T with
      | zero => simp
      | succ T ih =>
        have hfin := multiCausalTrajectoryPMF_support_finite ρ hρ₀ hρ₁ φ j₀ T
        have hstep : θ i + multiCausalStepExpected ρ hρ₀ hρ₁ (fun j _ ↦ V i (j i)) φ j₀ T -
              multiCausalStepExpected ρ hρ₀ hρ₁ (fun j _ ↦ V i (j i)) φ j₀ (T + 1) ≤
            multiCausalStepExpected ρ hρ₀ hρ₁ (fun j d ↦ cost i (j i) + W * boolInd (d i))
              φ j₀ T := by
          rw [multiCausalStepExpected_succ_coord, multiCausalStepExpected_def,
            multiCausalStepExpected_def, ← pmf_tsum_add_sub hfin (θ i)]
          exact pmf_tsum_mono hfin fun w ↦
            bellman_ineq_of_satisfiesACOE (hACOE i) (w (Fin.last T) i) (φ T w i)
        rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]; linarith
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hcoord i
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm] at hsum
  refine hsum.trans_eq (Finset.sum_congr rfl fun t _ ↦ ?_)
  exact (pmf_tsum_sum (multiCausalTrajectoryPMF_support_finite ρ hρ₀ hρ₁ φ j₀ t) Finset.univ _).symm

/-- Multi-user Lagrangian lower-bound decoupling when each user has a bounded ACOE solution. -/
theorem le_multiCausalLagrangian_of_satisfiesACOE_bdd {cost : Fin Nu → ℕ+ → ℝ} {W : ℝ} {M : ℕ}
    {θ B : Fin Nu → ℝ} {V : Fin Nu → ℕ+ → ℝ}
    (hACOE : ∀ i, SatisfiesACOE (fun j _ ↦ -cost i j) (fun _ d ↦ boolInd d)
      (slotExpectationOp (ρ i)) W (-θ i) (fun j ↦ -V i j))
    (hB : ∀ i j, |V i j| ≤ B i) (φ : MultiCausalPolicy Nu) (j₀ : Fin Nu → ℕ+) :
    (((∑ i : Fin Nu, θ i) - W * (M : ℝ) : ℝ) : EReal) ≤
      multiCausalLagrangian ρ hρ₀ hρ₁ cost W M φ j₀ := by
  have hlim : Tendsto (fun T : ℕ ↦ ((∑ i, θ i) - W * (M : ℝ)) +
      ((∑ i, V i (j₀ i)) - ∑ i, B i) / (T : ℝ)) atTop (𝓝 ((∑ i, θ i) - W * (M : ℝ))) := by
    simpa only [add_zero] using
      tendsto_const_nhds.add (tendsto_const_div_nat ((∑ i, V i (j₀ i)) - ∑ i, B i))
  refine coe_le_limsup_of_eventually_le hlim ?_
  filter_upwards [eventually_ge_atTop 1] with T hT1
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfin := multiCausalTrajectoryPMF_support_finite ρ hρ₀ hρ₁ φ j₀ T
  have hVB : ∑ i : Fin Nu, multiCausalStepExpected ρ hρ₀ hρ₁ (fun j _ ↦ V i (j i)) φ j₀ T ≤
      ∑ i : Fin Nu, B i := Finset.sum_le_sum fun i _ ↦
    (pmf_tsum_mono hfin fun w ↦ (le_abs_self _).trans (hB i _)).trans_eq
      (pmf_tsum_mul_const hfin (B i))
  have htot := multiCausal_total_sum_ge_of_satisfiesACOE ρ hρ₀ hρ₁ hACOE φ j₀ T
  have hdiv := div_le_div_of_nonneg_right
    (show (T : ℝ) * (∑ i, θ i) + (∑ i, V i (j₀ i)) - ∑ i, B i ≤
      ∑ t ∈ Finset.range T, multiCausalStepExpected ρ hρ₀ hρ₁
        (fun j d ↦ ∑ i : Fin Nu, (cost i (j i) + W * boolInd (d i))) φ j₀ t by linarith) hTpos.le
  rw [multiCausalFiniteLagrangian]
  have hEq : ((T : ℝ) * (∑ i, θ i) + (∑ i, V i (j₀ i)) - ∑ i, B i) / (T : ℝ) - W * (M : ℝ) =
      ((∑ i, θ i) - W * (M : ℝ)) + ((∑ i, V i (j₀ i)) - ∑ i, B i) / (T : ℝ) := by
    field_simp [hTpos.ne']; ring
  linarith

/-- Multi-user Lagrangian lower-bound decoupling for linearly growing relative value functions
`V i j ≤ C₁ i * j + C₀ i` under nonnegative linearly coercive user costs. -/
theorem le_multiCausalLagrangian_of_satisfiesACOE_linear {cost : Fin Nu → ℕ+ → ℝ} {W : ℝ} {M : ℕ}
    {θ c₀ c₁ C₁ C₀ : Fin Nu → ℝ} {V : Fin Nu → ℕ+ → ℝ}
    (hACOE : ∀ i, SatisfiesACOE (fun j _ ↦ -cost i j) (fun _ d ↦ boolInd d)
      (slotExpectationOp (ρ i)) W (-θ i) (fun j ↦ -V i j))
    (hW : 0 ≤ W) (hcost : ∀ i j, 0 ≤ cost i j) (hc₀ : ∀ i, 0 < c₀ i)
    (hage : ∀ (i : Fin Nu) (j : ℕ+), (j : ℝ) ≤ c₀ i * cost i j + c₁ i)
    (hV : ∀ (i : Fin Nu) (j : ℕ+), V i j ≤ C₁ i * (j : ℝ) + C₀ i)
    (φ : MultiCausalPolicy Nu) (j₀ : Fin Nu → ℕ+) :
    (((∑ i : Fin Nu, θ i) - W * (M : ℝ) : ℝ) : EReal) ≤
      multiCausalLagrangian ρ hρ₀ hρ₁ cost W M φ j₀ := by
  by_cases htop : multiCausalLagrangian ρ hρ₀ hρ₁ cost W M φ j₀ = ⊤
  · rw [htop]; exact le_top
  · obtain ⟨L, hL⟩ := eventually_le_of_limsup_lt_top (lt_top_iff_ne_top.mpr htop)
    have hage_lim : ∀ i : Fin Nu, Tendsto (fun T : ℕ ↦
        multiCausalStepExpected ρ hρ₀ hρ₁ (fun j _ ↦ (j i : ℝ)) φ j₀ T / (T : ℝ)) atTop (𝓝 0) :=
      fun i ↦ by
        have hstep : ∀ t : ℕ, multiCausalStepExpected ρ hρ₀ hρ₁ (fun j _ ↦ (j i : ℝ)) φ j₀ (t + 1) ≤
            multiCausalStepExpected ρ hρ₀ hρ₁ (fun j _ ↦ (j i : ℝ)) φ j₀ t + 1 := fun t ↦ by
          have hfin := multiCausalTrajectoryPMF_support_finite ρ hρ₀ hρ₁ φ j₀ t
          rw [multiCausalStepExpected_succ_coord (f := fun k : ℕ+ ↦ (k : ℝ))]
          exact (pmf_tsum_mono hfin fun w ↦
            slotExpectationOp_age_le (hρ₀ i) (φ t w i) (w (Fin.last t) i)).trans_eq
            (by simpa only [one_mul, multiCausalStepExpected_def] using
              pmf_tsum_affine hfin 1 1 fun w ↦ (w (Fin.last t) i : ℝ))
        refine tendsto_div_zero_of_step_le_of_avg_le
          (fun t ↦ pmf_tsum_nonneg (multiCausalTrajectoryPMF_support_finite ρ hρ₀ hρ₁ φ j₀ t)
            fun _ ↦ Nat.cast_nonneg _)
          hstep (K := c₀ i * (L + W * (M : ℝ)) + c₁ i) ?_
        filter_upwards [hL, eventually_ge_atTop 1] with T hLT hT1
        have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
        have hpt : ∀ t : ℕ, multiCausalStepExpected ρ hρ₀ hρ₁ (fun j _ ↦ (j i : ℝ)) φ j₀ t ≤
            c₀ i * multiCausalStepExpected ρ hρ₀ hρ₁
              (fun j d ↦ ∑ k : Fin Nu, (cost k (j k) + W * boolInd (d k))) φ j₀ t + c₁ i :=
          fun t ↦ by
            have hfin := multiCausalTrajectoryPMF_support_finite ρ hρ₀ hρ₁ φ j₀ t
            rw [multiCausalStepExpected_def, multiCausalStepExpected_def,
              ← pmf_tsum_affine hfin (c₀ i) (c₁ i)]
            exact pmf_tsum_mono hfin fun w ↦ by
              have hle1 : cost i (w (Fin.last t) i) ≤
                  ∑ k : Fin Nu, (cost k (w (Fin.last t) k) + W * boolInd (φ t w k)) :=
                (le_add_of_nonneg_right (mul_nonneg hW (boolInd_nonneg _))).trans
                  (Finset.single_le_sum (fun k _ ↦ add_nonneg (hcost k _)
                    (mul_nonneg hW (boolInd_nonneg _))) (Finset.mem_univ i))
              nlinarith [hage i (w (Fin.last t) i), hc₀ i]
        have hsum : ∑ t ∈ Finset.range T,
              multiCausalStepExpected ρ hρ₀ hρ₁ (fun j _ ↦ (j i : ℝ)) φ j₀ t ≤
            c₀ i * (∑ t ∈ Finset.range T, multiCausalStepExpected ρ hρ₀ hρ₁
              (fun j d ↦ ∑ k : Fin Nu, (cost k (j k) + W * boolInd (d k))) φ j₀ t) +
              (T : ℝ) * c₁ i :=
          (Finset.sum_le_sum fun t _ ↦ hpt t).trans_eq (by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
              nsmul_eq_mul])
        rw [multiCausalFiniteLagrangian] at hLT
        have hdiv := div_le_div_of_nonneg_right hsum hTpos.le
        have hEq : (c₀ i * (∑ t ∈ Finset.range T, multiCausalStepExpected ρ hρ₀ hρ₁
              (fun j d ↦ ∑ k : Fin Nu, (cost k (j k) + W * boolInd (d k))) φ j₀ t) +
              (T : ℝ) * c₁ i) / (T : ℝ) =
            c₀ i * ((∑ t ∈ Finset.range T, multiCausalStepExpected ρ hρ₀ hρ₁
              (fun j d ↦ ∑ k : Fin Nu, (cost k (j k) + W * boolInd (d k))) φ j₀ t) / (T : ℝ)) +
              c₁ i := by field_simp [hTpos.ne']
        nlinarith [hc₀ i]
    let C₁' : Fin Nu → ℝ := fun i ↦ max (C₁ i) 0
    have hlim : Tendsto (fun T : ℕ ↦
        ((∑ i, θ i) - W * (M : ℝ)) + ((∑ i, V i (j₀ i)) - ∑ i, C₀ i) / (T : ℝ) -
          ∑ i : Fin Nu, C₁' i *
            (multiCausalStepExpected ρ hρ₀ hρ₁ (fun j _ ↦ (j i : ℝ)) φ j₀ T / (T : ℝ)))
        atTop (𝓝 ((∑ i, θ i) - W * (M : ℝ))) := by
      have h2 : Tendsto (fun T : ℕ ↦ ∑ i : Fin Nu, C₁' i *
          (multiCausalStepExpected ρ hρ₀ hρ₁ (fun j _ ↦ (j i : ℝ)) φ j₀ T / (T : ℝ)))
          atTop (𝓝 0) := by
        have hsum0 := tendsto_finsetSum Finset.univ
          (f := fun (i : Fin Nu) (T : ℕ) ↦ C₁' i *
            (multiCausalStepExpected ρ hρ₀ hρ₁ (fun j _ ↦ (j i : ℝ)) φ j₀ T / (T : ℝ)))
          (a := fun _ ↦ (0 : ℝ))
          fun i _ ↦ by simpa only [mul_zero] using (hage_lim i).const_mul (C₁' i)
        simpa only [Finset.sum_const_zero] using hsum0
      simpa only [add_zero, sub_zero] using
        (tendsto_const_nhds.add (tendsto_const_div_nat ((∑ i, V i (j₀ i)) - ∑ i, C₀ i))).sub h2
    refine coe_le_limsup_of_eventually_le hlim ?_
    filter_upwards [eventually_ge_atTop 1] with T hT1
    have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
    have hfin := multiCausalTrajectoryPMF_support_finite ρ hρ₀ hρ₁ φ j₀ T
    have hVT : ∑ i : Fin Nu, multiCausalStepExpected ρ hρ₀ hρ₁ (fun j _ ↦ V i (j i)) φ j₀ T ≤
        (∑ i, C₁' i * multiCausalStepExpected ρ hρ₀ hρ₁ (fun j _ ↦ (j i : ℝ)) φ j₀ T) +
          ∑ i, C₀ i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [multiCausalStepExpected_def, multiCausalStepExpected_def,
        ← pmf_tsum_affine hfin (C₁' i) (C₀ i)]
      exact pmf_tsum_mono hfin fun w ↦ (hV i _).trans <| by
        linarith [mul_le_mul_of_nonneg_right (le_max_left (C₁ i) 0)
          (Nat.cast_nonneg (w (Fin.last T) i : ℕ) : (0 : ℝ) ≤ (w (Fin.last T) i : ℝ))]
    have htot := multiCausal_total_sum_ge_of_satisfiesACOE ρ hρ₀ hρ₁ hACOE φ j₀ T
    rw [multiCausalFiniteLagrangian]
    have hdiv_sum : (∑ i : Fin Nu, C₁' i *
          multiCausalStepExpected ρ hρ₀ hρ₁ (fun j _ ↦ (j i : ℝ)) φ j₀ T) / (T : ℝ) =
        ∑ i : Fin Nu, C₁' i *
          (multiCausalStepExpected ρ hρ₀ hρ₁ (fun j _ ↦ (j i : ℝ)) φ j₀ T / (T : ℝ)) := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hdiv := div_le_div_of_nonneg_right
      (show (T : ℝ) * (∑ i, θ i) + (∑ i, V i (j₀ i)) -
        ((∑ i, C₁' i * multiCausalStepExpected ρ hρ₀ hρ₁ (fun j _ ↦ (j i : ℝ)) φ j₀ T) +
          ∑ i, C₀ i) ≤
        ∑ t ∈ Finset.range T, multiCausalStepExpected ρ hρ₀ hρ₁
          (fun j d ↦ ∑ i : Fin Nu, (cost i (j i) + W * boolInd (d i))) φ j₀ t by linarith)
      hTpos.le
    have hEq : ((T : ℝ) * (∑ i, θ i) + (∑ i, V i (j₀ i)) -
          ((∑ i, C₁' i * multiCausalStepExpected ρ hρ₀ hρ₁ (fun j _ ↦ (j i : ℝ)) φ j₀ T) +
            ∑ i, C₀ i)) / (T : ℝ) - W * (M : ℝ) =
        ((∑ i, θ i) - W * (M : ℝ)) + ((∑ i, V i (j₀ i)) - ∑ i, C₀ i) / (T : ℝ) -
          (∑ i, C₁' i * multiCausalStepExpected ρ hρ₀ hρ₁ (fun j _ ↦ (j i : ℝ)) φ j₀ T) /
            (T : ℝ) := by field_simp [hTpos.ne']; ring
    linarith

/-- Finite-horizon Lagrangian of a product causal policy decomposes into the sum of single-user
finite averages minus `W * M`. -/
theorem multiCausalFiniteLagrangian_product (cost : Fin Nu → ℕ+ → ℝ) (W : ℝ) (M : ℕ)
    (φ : Fin Nu → SingleCausalPolicy) (j₀ : Fin Nu → ℕ+) (T : ℕ) :
    multiCausalFiniteLagrangian ρ hρ₀ hρ₁ cost W M (productMultiCausalPolicy φ) j₀ T =
      (∑ i : Fin Nu, singleCausalFiniteAvg (ρ i) (hρ₀ i) (hρ₁ i) (cost i) W (φ i) (j₀ i) T) -
        W * (M : ℝ) := by
  rw [multiCausalFiniteLagrangian]
  congr 1; simp_rw [singleCausalFiniteAvg, ← Finset.sum_div]; congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [multiCausalStepExpected_def,
    pmf_tsum_sum (multiCausalTrajectoryPMF_support_finite ρ hρ₀ hρ₁ _ j₀ t) Finset.univ]
  exact Finset.sum_congr rfl fun i _ ↦
    multiCausalStepExpected_product_coord ρ hρ₀ hρ₁ i (fun j d ↦ cost i j + W * boolInd d) φ j₀ t

/-- Exact long-run Lagrangian evaluation of a product causal policy whose marginals converge. -/
theorem multiCausalLagrangian_product_eq (cost : Fin Nu → ℕ+ → ℝ) (W : ℝ) (M : ℕ)
    (φ : Fin Nu → SingleCausalPolicy) (j₀ : Fin Nu → ℕ+) {θ : Fin Nu → ℝ}
    (hlim : ∀ i, Tendsto (singleCausalFiniteAvg (ρ i) (hρ₀ i) (hρ₁ i) (cost i) W (φ i) (j₀ i))
      atTop (𝓝 (θ i))) :
    multiCausalLagrangian ρ hρ₀ hρ₁ cost W M (productMultiCausalPolicy φ) j₀ =
      (((∑ i : Fin Nu, θ i) - W * (M : ℝ) : ℝ) : EReal) := by
  have hprod : Tendsto (multiCausalFiniteLagrangian ρ hρ₀ hρ₁ cost W M
      (productMultiCausalPolicy φ) j₀) atTop (𝓝 ((∑ i, θ i) - W * (M : ℝ))) := by
    rw [show multiCausalFiniteLagrangian ρ hρ₀ hρ₁ cost W M (productMultiCausalPolicy φ) j₀ =
      fun T ↦ (∑ i, singleCausalFiniteAvg (ρ i) (hρ₀ i) (hρ₁ i) (cost i) W (φ i) (j₀ i) T) -
        W * (M : ℝ) from funext (multiCausalFiniteLagrangian_product ρ hρ₀ hρ₁ cost W M φ j₀)]
    exact (tendsto_finsetSum Finset.univ fun i _ ↦ hlim i).sub tendsto_const_nhds
  exact ((continuous_coe_real_ereal.tendsto _).comp hprod).limsup_eq

/-- Exact attainment of the decoupled multi-user Lagrangian value by a product stationary policy
solving the per-user policy Poisson equations with sublinear expected ages. -/
theorem multiCausalLagrangian_product_stationary_eq_of_satisfiesPolicyPoisson_linear
    {cost : Fin Nu → ℕ+ → ℝ} {W : ℝ} (M : ℕ) {θ C₁ C₀ : Fin Nu → ℝ} {V : Fin Nu → ℕ+ → ℝ}
    {π : Fin Nu → ℕ+ → Bool}
    (hPoiss : ∀ i, SatisfiesPolicyPoisson (fun j _ ↦ -cost i j) (fun _ d ↦ boolInd d)
      (slotExpectationOp (ρ i)) W (π i) (-θ i) (fun j ↦ -V i j))
    (hV : ∀ i j, |V i j| ≤ C₁ i * (j : ℝ) + C₀ i) (j₀ : Fin Nu → ℕ+)
    (hage : ∀ i, Tendsto (fun T : ℕ ↦
        ((policyTransitionOp (slotExpectationOp (ρ i)) (π i))^[T] (fun j ↦ (j : ℝ))) (j₀ i) /
          (T : ℝ)) atTop (𝓝 0)) :
    multiCausalLagrangian ρ hρ₀ hρ₁ cost W M
        (productMultiCausalPolicy fun i ↦ stationaryCausalPolicy (π i)) j₀ =
      (((∑ i : Fin Nu, θ i) - W * (M : ℝ) : ℝ) : EReal) :=
  multiCausalLagrangian_product_eq ρ hρ₀ hρ₁ cost W M
    (fun i ↦ stationaryCausalPolicy (π i)) j₀ fun i ↦
      tendsto_singleCausalFiniteAvg_of_satisfiesPolicyPoisson_linear (ρ i) (hρ₀ i) (hρ₁ i)
        (hPoiss i) (hV i) (j₀ i) (hage i)

/-- Combined weak duality and decoupling lower bound on the long-run penalty cost of any
relaxed-feasible multi-user causal policy in the bounded relative-value case. -/
theorem le_multiCausalLongRunCost_of_satisfiesACOE_bdd {cost : Fin Nu → ℕ+ → ℝ} {W : ℝ}
    (hW : 0 ≤ W) {M : ℕ} {θ B : Fin Nu → ℝ} {V : Fin Nu → ℕ+ → ℝ}
    (hACOE : ∀ i, SatisfiesACOE (fun j _ ↦ -cost i j) (fun _ d ↦ boolInd d)
      (slotExpectationOp (ρ i)) W (-θ i) (fun j ↦ -V i j))
    (hB : ∀ i j, |V i j| ≤ B i) {φ : MultiCausalPolicy Nu} {j₀ : Fin Nu → ℕ+}
    (hfeas : IsRelaxedResourceFeasible ρ hρ₀ hρ₁ M φ j₀) :
    (((∑ i : Fin Nu, θ i) - W * (M : ℝ) : ℝ) : EReal) ≤
      multiCausalLongRunCost ρ hρ₀ hρ₁ cost φ j₀ :=
  (le_multiCausalLagrangian_of_satisfiesACOE_bdd ρ hρ₀ hρ₁ hACOE hB φ j₀).trans
    (multiCausalLagrangian_le_multiCausalLongRunCost ρ hρ₀ hρ₁ cost hW hfeas)

/-- Combined weak duality and decoupling lower bound on the long-run penalty cost of any
relaxed-feasible multi-user causal policy in the linear-growth relative-value case. -/
theorem le_multiCausalLongRunCost_of_satisfiesACOE_linear {cost : Fin Nu → ℕ+ → ℝ} {W : ℝ}
    (hW : 0 ≤ W) {M : ℕ} {θ c₀ c₁ C₁ C₀ : Fin Nu → ℝ} {V : Fin Nu → ℕ+ → ℝ}
    (hACOE : ∀ i, SatisfiesACOE (fun j _ ↦ -cost i j) (fun _ d ↦ boolInd d)
      (slotExpectationOp (ρ i)) W (-θ i) (fun j ↦ -V i j))
    (hcost : ∀ i j, 0 ≤ cost i j) (hc₀ : ∀ i, 0 < c₀ i)
    (hage : ∀ (i : Fin Nu) (j : ℕ+), (j : ℝ) ≤ c₀ i * cost i j + c₁ i)
    (hV : ∀ (i : Fin Nu) (j : ℕ+), V i j ≤ C₁ i * (j : ℝ) + C₀ i)
    {φ : MultiCausalPolicy Nu} {j₀ : Fin Nu → ℕ+}
    (hfeas : IsRelaxedResourceFeasible ρ hρ₀ hρ₁ M φ j₀) :
    (((∑ i : Fin Nu, θ i) - W * (M : ℝ) : ℝ) : EReal) ≤
      multiCausalLongRunCost ρ hρ₀ hρ₁ cost φ j₀ :=
  (le_multiCausalLagrangian_of_satisfiesACOE_linear ρ hρ₀ hρ₁ hACOE hW hcost hc₀ hage hV φ
    j₀).trans (multiCausalLagrangian_le_multiCausalLongRunCost ρ hρ₀ hρ₁ cost hW hfeas)

end MultiUserRMAB

end Papers.arxiv_2102_03245
