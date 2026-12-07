module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangyu Li, Xin Sun, Tianwei Hou, Anna Li,
   Yuanwei Liu, Arumugam Nallanathan, "Rate Maximization for Multi-Waveguide PASS: A
   Hierarchical User Scheduling and Joint Optimization Framework", arXiv:2605.29627 (v1),
   https://arxiv.org/abs/2605.29627v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_29627.AlternatingOptimization
public import PaperLib.Optimization.NonlinearProgramming.MFCQ
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Sequences
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# KKT Limit-Point Convergence for Fractional Power-Allocation SCA

This module formalizes the Karush–Kuhn–Tucker (KKT) limit-point convergence theorem for the
fractional-programming SCA power-allocation algorithm (Section III-C.2, Problem `(41)` and
Algorithm 4) of Li, Sun, Hou, Li, Liu, and Nallanathan (*Rate Maximization for Multi-Waveguide
PASS: A Hierarchical User Scheduling and Joint Optimization Framework*, `arXiv:2605.29627v1`).

## Main declarations

- `powerAllocNLP`, `powerScaNLP`: canonical `Optimization.NonlinearProgram` formulations of
  Problem `(41)` (minimizing `-powerSumRate` subject to polynomial minimum-rate constraints `C2'`
  and per-slot power budgets `C3`) and its convex SCA surrogate subproblem around `w₀`.
- `isFeasible_powerAllocNLP_iff`, `isFeasible_powerScaNLP_iff`: exact equivalence with
  `IsMinRateFeasible ∧ IsPowerBudgetFeasible` and `IsSurrogateMinRateFeasible ∧
  IsPowerBudgetFeasible`.
- `IsPowerScaSlater`: Slater interior point predicate for the convex surrogate feasible set at
  `w₀` (strict surrogate minimum-rate and strict per-slot power budget).
- `hasMFCQ_powerScaNLP_of_slater`, `hasMFCQ_powerAllocNLP_of_slater`: verification of
  Mangasarian–Fromovitz constraint qualification (`Optimization.NonlinearProgram.HasMFCQ`) from
  Slater's condition.
- `isCompact_activePowerFeasible`: compactness of the active-coordinate bounded power-allocation
  set (`IsPowerBudgetFeasible` with zero unused off-waveguide weights).
- `powerSca_iter_optimal_converges_kkt`: full KKT limit-point convergence theorem proving that
  for an optimal SCA iterate sequence `w`, `(1)` feasibility and monotonicity hold and the sum
  rate converges to a finite limit `L`, `(2)` when unused off-waveguide weights vanish the sequence
  admits a convergent subsequence in the feasible set, and `(3)` every cluster/limit point `w*`
  satisfying Slater's condition is a KKT point of the original nonlinear program `powerAllocNLP`.
- `passGeometry_powerAllocNLP_slater_kkt_witness`: non-vacuous intended-domain witness verifying
  joint satisfiability of `IsPowerScaSlater`, `HasMFCQ`, and `powerSca_iter_optimal_converges_kkt`
  on a multi-waveguide `PassGeometry`.
-/

@[expose] public section

namespace Papers.arxiv_2605_29627

open scoped Topology

/-! ### Canonical Nonlinear Programs for Problem (41) and Its SCA Surrogate -/

/-- Canonical `Optimization.NonlinearProgram` formulation of the fractional power-allocation
problem `(41)` (`\max_w R_{\text{sum}}(w)` rewritten as `\min_w (-R_{\text{sum}}(w))`) subject to
polynomial minimum-rate constraints `C2'` (`Sum.inl k`) and per-slot power budgets `C3`
(`Sum.inr t`), with `0 ≤ ineqCon j w`. -/
noncomputable def powerAllocNLP {K M T : ℕ} (H : Fin K → Fin M → ℂ) (m_of : Fin K → Fin M)
    (t_of : Fin K → Fin T) (κ : Fin M → Fin T → Fin K) (σSq P R_min : ℝ) :
    Optimization.NonlinearProgram (Fin K → Fin M → ℂ) Empty (Fin K ⊕ Fin T) where
  obj w := -powerSumRate H m_of t_of κ σSq w
  eqCon := Empty.elim
  ineqCon j w := match j with
    | Sum.inl k => activeSigPow H m_of w k -
        activeInterfPlusNoise H m_of t_of κ σSq w k * (2 ^ ((T : ℝ) * R_min) - 1)
    | Sum.inr t => P - ∑ m : Fin M, ‖w (κ m t) m‖ ^ 2

/-- Definitional unfolding of `(powerAllocNLP ...).obj`. -/
@[simp]
theorem powerAllocNLP_obj {K M T : ℕ} (H : Fin K → Fin M → ℂ) (m_of : Fin K → Fin M)
    (t_of : Fin K → Fin T) (κ : Fin M → Fin T → Fin K) (σSq P R_min : ℝ)
    (w : Fin K → Fin M → ℂ) :
    (powerAllocNLP H m_of t_of κ σSq P R_min).obj w =
      -powerSumRate H m_of t_of κ σSq w := rfl

/-- Definitional unfolding of `(powerAllocNLP ...).ineqCon` on minimum-rate index `Sum.inl k`. -/
@[simp]
theorem powerAllocNLP_ineqCon_inl {K M T : ℕ} (H : Fin K → Fin M → ℂ) (m_of : Fin K → Fin M)
    (t_of : Fin K → Fin T) (κ : Fin M → Fin T → Fin K) (σSq P R_min : ℝ)
    (k : Fin K) (w : Fin K → Fin M → ℂ) :
    (powerAllocNLP H m_of t_of κ σSq P R_min).ineqCon (Sum.inl k) w =
      activeSigPow H m_of w k -
        activeInterfPlusNoise H m_of t_of κ σSq w k * (2 ^ ((T : ℝ) * R_min) - 1) := rfl

/-- Definitional unfolding of `(powerAllocNLP ...).ineqCon` on power-budget index `Sum.inr t`. -/
@[simp]
theorem powerAllocNLP_ineqCon_inr {K M T : ℕ} (H : Fin K → Fin M → ℂ) (m_of : Fin K → Fin M)
    (t_of : Fin K → Fin T) (κ : Fin M → Fin T → Fin K) (σSq P R_min : ℝ)
    (t : Fin T) (w : Fin K → Fin M → ℂ) :
    (powerAllocNLP H m_of t_of κ σSq P R_min).ineqCon (Sum.inr t) w =
      P - ∑ m : Fin M, ‖w (κ m t) m‖ ^ 2 := rfl

/-- Canonical `Optimization.NonlinearProgram` formulation of the convex SCA surrogate subproblem
around operating point `w₀`: minimize `-powerScaTotalSurrogate ... w w₀` subject to convex
surrogate minimum-rate constraints `\overline{C2}'` (`Sum.inl k`) and per-slot power budgets `C3`
(`Sum.inr t`). -/
noncomputable def powerScaNLP {K M T : ℕ} (H : Fin K → Fin M → ℂ) (m_of : Fin K → Fin M)
    (t_of : Fin K → Fin T) (κ : Fin M → Fin T → Fin K) (σSq P R_min : ℝ)
    (w₀ : Fin K → Fin M → ℂ) :
    Optimization.NonlinearProgram (Fin K → Fin M → ℂ) Empty (Fin K ⊕ Fin T) where
  obj w := -powerScaTotalSurrogate H m_of t_of κ σSq w w₀
  eqCon := Empty.elim
  ineqCon j w := match j with
    | Sum.inl k => powerSurrogate (H k (m_of k)) (w k (m_of k)) (w₀ k (m_of k)) -
        activeInterfPlusNoise H m_of t_of κ σSq w k * (2 ^ ((T : ℝ) * R_min) - 1)
    | Sum.inr t => P - ∑ m : Fin M, ‖w (κ m t) m‖ ^ 2

/-- Definitional unfolding of `(powerScaNLP ...).obj`. -/
@[simp]
theorem powerScaNLP_obj {K M T : ℕ} (H : Fin K → Fin M → ℂ) (m_of : Fin K → Fin M)
    (t_of : Fin K → Fin T) (κ : Fin M → Fin T → Fin K) (σSq P R_min : ℝ)
    (w₀ w : Fin K → Fin M → ℂ) :
    (powerScaNLP H m_of t_of κ σSq P R_min w₀).obj w =
      -powerScaTotalSurrogate H m_of t_of κ σSq w w₀ := rfl

/-- Definitional unfolding of `(powerScaNLP ...).ineqCon` on `Sum.inl k`. -/
@[simp]
theorem powerScaNLP_ineqCon_inl {K M T : ℕ} (H : Fin K → Fin M → ℂ) (m_of : Fin K → Fin M)
    (t_of : Fin K → Fin T) (κ : Fin M → Fin T → Fin K) (σSq P R_min : ℝ)
    (w₀ : Fin K → Fin M → ℂ) (k : Fin K) (w : Fin K → Fin M → ℂ) :
    (powerScaNLP H m_of t_of κ σSq P R_min w₀).ineqCon (Sum.inl k) w =
      powerSurrogate (H k (m_of k)) (w k (m_of k)) (w₀ k (m_of k)) -
        activeInterfPlusNoise H m_of t_of κ σSq w k * (2 ^ ((T : ℝ) * R_min) - 1) := rfl

/-- Definitional unfolding of `(powerScaNLP ...).ineqCon` on `Sum.inr t`. -/
@[simp]
theorem powerScaNLP_ineqCon_inr {K M T : ℕ} (H : Fin K → Fin M → ℂ) (m_of : Fin K → Fin M)
    (t_of : Fin K → Fin T) (κ : Fin M → Fin T → Fin K) (σSq P R_min : ℝ)
    (w₀ : Fin K → Fin M → ℂ) (t : Fin T) (w : Fin K → Fin M → ℂ) :
    (powerScaNLP H m_of t_of κ σSq P R_min w₀).ineqCon (Sum.inr t) w =
      P - ∑ m : Fin M, ‖w (κ m t) m‖ ^ 2 := rfl

/-- Exact feasibility equivalence for `powerAllocNLP` under `0 < T` and `0 < σSq`. -/
theorem isFeasible_powerAllocNLP_iff {K M T : ℕ} (hT : 0 < T) (H : Fin K → Fin M → ℂ)
    (m_of : Fin K → Fin M) (t_of : Fin K → Fin T) (κ : Fin M → Fin T → Fin K)
    {σSq : ℝ} (hσ : 0 < σSq) (P R_min : ℝ) (w : Fin K → Fin M → ℂ) :
    (powerAllocNLP H m_of t_of κ σSq P R_min).IsFeasible w ↔
      IsMinRateFeasible H m_of t_of κ σSq R_min w ∧ IsPowerBudgetFeasible κ P w := by
  have hb_pos : ∀ k, 0 < activeInterfPlusNoise H m_of t_of κ σSq w k := fun k => by
    rw [activeInterfPlusNoise_def]
    linarith [sq_nonneg ‖∑ i ∈ Finset.univ.erase (m_of k), H k i * w (κ i (t_of k)) i‖]
  have ha_nn : ∀ k, 0 ≤ activeSigPow H m_of w k := fun k => by
    rw [activeSigPow_def]; exact sq_nonneg _
  rw [Optimization.NonlinearProgram.isFeasible_iff]
  constructor
  · rintro ⟨_, hineq⟩
    refine ⟨fun k => ?_, fun t => ?_⟩
    · have hnn : 0 ≤ activeSigPow H m_of w k -
          activeInterfPlusNoise H m_of t_of κ σSq w k * (2 ^ ((T : ℝ) * R_min) - 1) :=
        hineq (Sum.inl k)
      rw [powerUserRate_def, minRate_iff_pow_ineq hT (ha_nn k) (hb_pos k) R_min]
      linarith
    · have hnn : 0 ≤ P - ∑ m : Fin M, ‖w (κ m t) m‖ ^ 2 := hineq (Sum.inr t)
      linarith
  · rintro ⟨hmin, hpow⟩
    refine ⟨fun e => e.elim, fun j => ?_⟩
    cases j with
    | inl k =>
      have hk := (minRate_iff_pow_ineq hT (ha_nn k) (hb_pos k) R_min).mp (hmin k)
      simp only [powerAllocNLP_ineqCon_inl]
      linarith
    | inr t =>
      simp only [powerAllocNLP_ineqCon_inr]
      linarith [hpow t]

/-- Exact feasibility equivalence for `powerScaNLP`. -/
theorem isFeasible_powerScaNLP_iff {K M T : ℕ} (H : Fin K → Fin M → ℂ) (m_of : Fin K → Fin M)
    (t_of : Fin K → Fin T) (κ : Fin M → Fin T → Fin K) (σSq P R_min : ℝ)
    (w₀ w : Fin K → Fin M → ℂ) :
    (powerScaNLP H m_of t_of κ σSq P R_min w₀).IsFeasible w ↔
      IsSurrogateMinRateFeasible H m_of t_of κ σSq R_min w w₀ ∧ IsPowerBudgetFeasible κ P w := by
  rw [Optimization.NonlinearProgram.isFeasible_iff]
  constructor
  · rintro ⟨_, hineq⟩
    refine ⟨fun k => ?_, fun t => ?_⟩
    · have hk := hineq (Sum.inl k)
      simp only [powerScaNLP_ineqCon_inl] at hk
      linarith
    · have ht := hineq (Sum.inr t)
      simp only [powerScaNLP_ineqCon_inr] at ht
      linarith
  · rintro ⟨hsurr, hpow⟩
    refine ⟨fun e => e.elim, fun j => ?_⟩
    cases j with
    | inl k =>
      simp only [powerScaNLP_ineqCon_inl]
      linarith [hsurr k]
    | inr t =>
      simp only [powerScaNLP_ineqCon_inr]
      linarith [hpow t]

/-- Slater's interior-point condition for the convex SCA surrogate subproblem at `w₀`: there exists
a strictly feasible power allocation `w_s` with strictly positive surrogate minimum-rate slack and
strictly positive per-slot power budget slack. -/
def IsPowerScaSlater {K M T : ℕ} (H : Fin K → Fin M → ℂ) (m_of : Fin K → Fin M)
    (t_of : Fin K → Fin T) (κ : Fin M → Fin T → Fin K) (σSq P R_min : ℝ)
    (w₀ : Fin K → Fin M → ℂ) : Prop :=
  ∃ w_s : Fin K → Fin M → ℂ,
    ∀ j : Fin K ⊕ Fin T, 0 < (powerScaNLP H m_of t_of κ σSq P R_min w₀).ineqCon j w_s

/-- Definitional unfolding of `IsPowerScaSlater`. -/
theorem isPowerScaSlater_def {K M T : ℕ} (H : Fin K → Fin M → ℂ) (m_of : Fin K → Fin M)
    (t_of : Fin K → Fin T) (κ : Fin M → Fin T → Fin K) (σSq P R_min : ℝ)
    (w₀ : Fin K → Fin M → ℂ) :
    IsPowerScaSlater H m_of t_of κ σSq P R_min w₀ =
      ∃ w_s : Fin K → Fin M → ℂ,
        ∀ j : Fin K ⊕ Fin T, 0 < (powerScaNLP H m_of t_of κ σSq P R_min w₀).ineqCon j w_s := rfl

/-! ### Differentiability, Continuity, Concavity, and MFCQ Transfer -/

private noncomputable def coordCLMKkt {K M : ℕ} (k : Fin K) (m : Fin M) :
    (Fin K → Fin M → ℂ) →L[ℝ] ℂ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin M => ℂ) m).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K => Fin M → ℂ) k)

private lemma hasFDerivAt_powerBudget_ineq {K M T : ℕ} (κ : Fin M → Fin T → Fin K) (P : ℝ)
    (t : Fin T) (w₀ : Fin K → Fin M → ℂ) :
    ∃ f' : (Fin K → Fin M → ℂ) →L[ℝ] ℝ,
      HasFDerivAt (fun w : Fin K → Fin M → ℂ => P - ∑ m : Fin M, ‖w (κ m t) m‖ ^ 2) f' w₀ := by
  have hterm : ∀ m : Fin M, ∃ fm : (Fin K → Fin M → ℂ) →L[ℝ] ℝ,
      HasFDerivAt (fun w : Fin K → Fin M → ℂ => ‖w (κ m t) m‖ ^ 2) fm w₀ := fun m => by
    obtain ⟨f', hf', _⟩ := hasFDerivAt_power_eq (1 : ℂ) (w₀ (κ m t) m)
    let L := coordCLMKkt (κ m t) m
    have hfun : (fun w : Fin K → Fin M → ℂ => ‖w (κ m t) m‖ ^ 2) =
        fun w => sigPow 1 (L w) := by
      ext w; simp [sigPow_def, L, coordCLMKkt]
    refine ⟨f'.comp L, ?_⟩
    rw [hfun]
    exact hf'.comp w₀ L.hasFDerivAt
  choose fm hfm using hterm
  refine ⟨-(∑ m : Fin M, fm m), ?_⟩
  have hsum : HasFDerivAt (fun w : Fin K → Fin M → ℂ => ∑ m : Fin M, ‖w (κ m t) m‖ ^ 2)
      (∑ m : Fin M, fm m) w₀ := HasFDerivAt.fun_sum fun m _ => hfm m
  exact hsum.const_sub P

private lemma powerScaNLP_ineqCon_inl_eq_neg {K M T : ℕ} (H : Fin K → Fin M → ℂ)
    (m_of : Fin K → Fin M) (t_of : Fin K → Fin T) (κ : Fin M → Fin T → Fin K)
    (σSq P R_min : ℝ) (w₀ : Fin K → Fin M → ℂ) (k : Fin K) :
    (powerScaNLP H m_of t_of κ σSq P R_min w₀).ineqCon (Sum.inl k) =
      fun w => -(activeInterfPlusNoise H m_of t_of κ σSq w k *
        (2 ^ ((T : ℝ) * R_min) - 1) -
          powerSurrogate (H k (m_of k)) (w k (m_of k)) (w₀ k (m_of k))) := by
  ext w; simp [powerScaNLP_ineqCon_inl]

private lemma fderiv_powerAllocNLP_eq_powerScaNLP {K M T : ℕ} (hT : 0 < T)
    (H : Fin K → Fin M → ℂ) (m_of : Fin K → Fin M) (t_of : Fin K → Fin T)
    (κ : Fin M → Fin T → Fin K) (hH : ∀ k, H k (m_of k) ≠ 0) {σSq : ℝ} (hσ : 0 < σSq)
    (P R_min : ℝ) {w₀ : Fin K → Fin M → ℂ} (hw₀ : ∀ k, w₀ k (m_of k) ≠ 0) :
    (∀ j, (powerAllocNLP H m_of t_of κ σSq P R_min).ineqCon j w₀ =
      (powerScaNLP H m_of t_of κ σSq P R_min w₀).ineqCon j w₀) ∧
    (fderiv ℝ (powerAllocNLP H m_of t_of κ σSq P R_min).obj w₀ =
      fderiv ℝ (powerScaNLP H m_of t_of κ σSq P R_min w₀).obj w₀) ∧
    (∀ j, fderiv ℝ ((powerAllocNLP H m_of t_of κ σSq P R_min).ineqCon j) w₀ =
      fderiv ℝ ((powerScaNLP H m_of t_of κ σSq P R_min w₀).ineqCon j) w₀) := by
  refine ⟨fun j => ?_, ?_, fun j => ?_⟩
  · cases j with
    | inl k =>
      simp only [powerAllocNLP_ineqCon_inl, powerScaNLP_ineqCon_inl, powerSurrogate_self,
        activeSigPow_def, sigPow_def]
    | inr t => rfl
  · obtain ⟨f', h1, h2⟩ := hasFDerivAt_powerScaTotalSurrogate_eq hT H m_of t_of κ hH hσ w₀ hw₀
    have hneg1 : HasFDerivAt (powerAllocNLP H m_of t_of κ σSq P R_min).obj (-f') w₀ := h1.neg
    have hneg2 : HasFDerivAt (powerScaNLP H m_of t_of κ σSq P R_min w₀).obj (-f') w₀ := h2.neg
    rw [hneg1.fderiv, hneg2.fderiv]
  · cases j with
    | inl k =>
      obtain ⟨_, f', h1, h2⟩ := hasFDerivAt_surrogateMinRate_eq H m_of t_of κ σSq R_min w₀ k
      have hneg1 : HasFDerivAt ((powerAllocNLP H m_of t_of κ σSq P R_min).ineqCon (Sum.inl k))
          (-f') w₀ := by
        have hfun : (powerAllocNLP H m_of t_of κ σSq P R_min).ineqCon (Sum.inl k) =
            fun w => -(activeInterfPlusNoise H m_of t_of κ σSq w k *
              (2 ^ ((T : ℝ) * R_min) - 1) - activeSigPow H m_of w k) := by
          ext w; simp [powerAllocNLP_ineqCon_inl]
        rw [hfun]; exact h1.neg
      have hneg2 : HasFDerivAt ((powerScaNLP H m_of t_of κ σSq P R_min w₀).ineqCon (Sum.inl k))
          (-f') w₀ := by
        rw [powerScaNLP_ineqCon_inl_eq_neg H m_of t_of κ σSq P R_min w₀ k]
        exact h2.neg
      rw [hneg1.fderiv, hneg2.fderiv]
    | inr t => rfl

private lemma concaveOn_powerScaNLP_ineqCon {K M T : ℕ} (H : Fin K → Fin M → ℂ)
    (m_of : Fin K → Fin M) (t_of : Fin K → Fin T) (κ : Fin M → Fin T → Fin K)
    (σSq P : ℝ) {R_min : ℝ} (hR : 0 ≤ R_min) (w₀ : Fin K → Fin M → ℂ) (j : Fin K ⊕ Fin T) :
    ConcaveOn ℝ Set.univ ((powerScaNLP H m_of t_of κ σSq P R_min w₀).ineqCon j) := by
  cases j with
  | inl k =>
    have hconv := convexOn_surrogateMinRate H m_of t_of κ σSq hR w₀ k
    rw [powerScaNLP_ineqCon_inl_eq_neg H m_of t_of κ σSq P R_min w₀ k]
    exact hconv.neg
  | inr t =>
    have hconv := convexOn_powerBudget κ t
    have hfun : (powerScaNLP H m_of t_of κ σSq P R_min w₀).ineqCon (Sum.inr t) =
        fun w => P + -(∑ m : Fin M, ‖w (κ m t) m‖ ^ 2) := by
      ext w; simp [powerScaNLP_ineqCon_inr, sub_eq_add_neg]
    rw [hfun]
    exact (concaveOn_const P convex_univ).add hconv.neg

private lemma concaveOn_le_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {g' : E →L[ℝ] ℝ} {x y : E}
    (hconc : ConcaveOn ℝ Set.univ g) (hg : HasFDerivAt g g' x) :
    g y - g x ≤ g' (y - x) := by
  have hline : HasDerivAt (fun s : ℝ => g (x + s • (y - x))) (g' (y - x)) 0 := by
    have haff : HasDerivAt (fun s : ℝ => x + s • (y - x)) (y - x) (0 : ℝ) := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).const_add x
    have hg₀ : HasFDerivAt g g' (x + (0 : ℝ) • (y - x)) := by simpa using hg
    exact hg₀.comp_hasDerivAt (0 : ℝ) haff
  have hle : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      g y - g x ≤ s⁻¹ * (g (x + s • (y - x)) - g x) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
    have heq : x + s • (y - x) = (1 - s) • x + s • y := by
      rw [sub_smul, one_smul, smul_sub]; abel
    have hstep := hconc.2 (Set.mem_univ x) (Set.mem_univ y)
      (show (0 : ℝ) ≤ 1 - s by linarith [hs.2]) hs.1.le (by ring)
    rw [← heq] at hstep
    simp only [smul_eq_mul] at hstep
    have hs_pos : 0 < s := hs.1
    have hmul : s * (g y - g x) ≤ g (x + s • (y - x)) - g x := by linarith
    calc g y - g x = s⁻¹ * (s * (g y - g x)) := by field_simp [hs_pos.ne']
      _ ≤ s⁻¹ * (g (x + s • (y - x)) - g x) :=
        mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hs_pos.le)
  have htend : Filter.Tendsto (fun s : ℝ => s⁻¹ * (g (x + s • (y - x)) - g x))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (g' (y - x))) := by
    have hslope := hline.tendsto_slope_zero_right
    simpa [slope_def_module, smul_eq_mul] using hslope
  exact ge_of_tendsto htend hle

/-- Differentiability of every inequality constraint of `powerScaNLP` at `w₀`. -/
private lemma differentiableAt_powerScaNLP_ineqCon {K M T : ℕ} (H : Fin K → Fin M → ℂ)
    (m_of : Fin K → Fin M) (t_of : Fin K → Fin T) (κ : Fin M → Fin T → Fin K)
    (σSq P R_min : ℝ) (w₀ : Fin K → Fin M → ℂ) (j : Fin K ⊕ Fin T) :
    DifferentiableAt ℝ ((powerScaNLP H m_of t_of κ σSq P R_min w₀).ineqCon j) w₀ := by
  cases j with
  | inl k =>
    obtain ⟨_, f', _, h2⟩ := hasFDerivAt_surrogateMinRate_eq H m_of t_of κ σSq R_min w₀ k
    rw [powerScaNLP_ineqCon_inl_eq_neg H m_of t_of κ σSq P R_min w₀ k]
    exact h2.neg.differentiableAt
  | inr t =>
    obtain ⟨f', hf'⟩ := hasFDerivAt_powerBudget_ineq κ P t w₀
    exact hf'.differentiableAt

/-- Slater's condition at `w₀` implies `HasMFCQ` for the convex surrogate program `powerScaNLP`. -/
theorem hasMFCQ_powerScaNLP_of_slater {K M T : ℕ} (H : Fin K → Fin M → ℂ) (m_of : Fin K → Fin M)
    (t_of : Fin K → Fin T) (κ : Fin M → Fin T → Fin K) (σSq P : ℝ) {R_min : ℝ} (hR : 0 ≤ R_min)
    {w₀ : Fin K → Fin M → ℂ} (hslater : IsPowerScaSlater H m_of t_of κ σSq P R_min w₀) :
    (powerScaNLP H m_of t_of κ σSq P R_min w₀).HasMFCQ w₀ := by
  obtain ⟨w_s, hws⟩ := hslater
  refine ⟨linearIndependent_empty_type, w_s - w₀, fun e => e.elim, fun j hj => ?_⟩
  have hconc := concaveOn_powerScaNLP_ineqCon H m_of t_of κ σSq P hR w₀ j
  have hdiff := differentiableAt_powerScaNLP_ineqCon H m_of t_of κ σSq P R_min w₀ j
  have hbound := concaveOn_le_fderiv (y := w_s) hconc hdiff.hasFDerivAt
  have hact : (powerScaNLP H m_of t_of κ σSq P R_min w₀).ineqCon j w₀ = 0 := hj
  linarith [hws j]

/-- Slater's condition at `w₀` implies `HasMFCQ` for the original nonlinear program `powerAllocNLP`
(because `powerAllocNLP` and `powerScaNLP` share identical values, active sets, and Fréchet
derivatives at `w₀`). -/
theorem hasMFCQ_powerAllocNLP_of_slater {K M T : ℕ} (hT : 0 < T) (H : Fin K → Fin M → ℂ)
    (m_of : Fin K → Fin M) (t_of : Fin K → Fin T) (κ : Fin M → Fin T → Fin K)
    (hH : ∀ k, H k (m_of k) ≠ 0) {σSq : ℝ} (hσ : 0 < σSq) (P : ℝ) {R_min : ℝ} (hR : 0 ≤ R_min)
    {w₀ : Fin K → Fin M → ℂ} (hw₀ : ∀ k, w₀ k (m_of k) ≠ 0)
    (hslater : IsPowerScaSlater H m_of t_of κ σSq P R_min w₀) :
    (powerAllocNLP H m_of t_of κ σSq P R_min).HasMFCQ w₀ := by
  have hmfcq_sca := hasMFCQ_powerScaNLP_of_slater H m_of t_of κ σSq P hR hslater
  obtain ⟨hval, _, hfderiv⟩ :=
    fderiv_powerAllocNLP_eq_powerScaNLP hT H m_of t_of κ hH hσ P R_min hw₀
  obtain ⟨_, d, _, hd⟩ := hmfcq_sca
  refine ⟨linearIndependent_empty_type, d, fun e => e.elim, fun j hj => ?_⟩
  rw [hfderiv j]
  exact hd j (by rw [Optimization.NonlinearProgram.mem_activeSet_iff, ← hval j]; exact hj)

/-! ### Continuity and Compactness Helpers -/

private lemma continuous_coord {K M : ℕ} (k : Fin K) (m : Fin M) :
    Continuous (fun w : Fin K → Fin M → ℂ => w k m) :=
  Continuous.comp (g := fun f : Fin M → ℂ => f m)
    (f := fun w : Fin K → Fin M → ℂ => w k) (continuous_apply m) (continuous_apply k)

private lemma continuous_activeSigPow {K M : ℕ} (H : Fin K → Fin M → ℂ)
    (m_of : Fin K → Fin M) (k : Fin K) :
    Continuous (fun w : Fin K → Fin M → ℂ => activeSigPow H m_of w k) := by
  have hfun : (fun w : Fin K → Fin M → ℂ => activeSigPow H m_of w k) =
      fun w => ‖H k (m_of k) * w k (m_of k)‖ ^ 2 := by
    ext w; rw [activeSigPow_def]
  rw [hfun]
  exact ((continuous_const.mul (continuous_coord k (m_of k))).norm).pow 2

private lemma continuous_activeInterfPlusNoise {K M T : ℕ} (H : Fin K → Fin M → ℂ)
    (m_of : Fin K → Fin M) (t_of : Fin K → Fin T) (κ : Fin M → Fin T → Fin K)
    (σSq : ℝ) (k : Fin K) :
    Continuous (fun w : Fin K → Fin M → ℂ => activeInterfPlusNoise H m_of t_of κ σSq w k) := by
  have hfun : (fun w : Fin K → Fin M → ℂ => activeInterfPlusNoise H m_of t_of κ σSq w k) =
      fun w => ‖∑ i ∈ Finset.univ.erase (m_of k), H k i * w (κ i (t_of k)) i‖ ^ 2 + σSq := by
    ext w; rw [activeInterfPlusNoise_def]
  rw [hfun]
  refine (((continuous_finsetSum _ fun i _ =>
    continuous_const.mul (continuous_coord (κ i (t_of k)) i)).norm).pow 2).add continuous_const

private lemma continuous_powerSumRate {K M T : ℕ} (H : Fin K → Fin M → ℂ)
    (m_of : Fin K → Fin M) (t_of : Fin K → Fin T) (κ : Fin M → Fin T → Fin K)
    {σSq : ℝ} (hσ : 0 < σSq) :
    Continuous (fun w : Fin K → Fin M → ℂ => powerSumRate H m_of t_of κ σSq w) := by
  have hfun : (fun w : Fin K → Fin M → ℂ => powerSumRate H m_of t_of κ σSq w) =
      fun w => ∑ k : Fin K, (1 / (T : ℝ)) *
        Real.log (1 + activeSigPow H m_of w k / activeInterfPlusNoise H m_of t_of κ σSq w k) /
          Real.log 2 := by
    ext w
    rw [powerSumRate_def]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [powerUserRate_def, Real.logb, mul_div_assoc]
  rw [hfun]
  refine continuous_finsetSum _ fun k _ => ?_
  have hb_ne : ∀ w : Fin K → Fin M → ℂ, activeInterfPlusNoise H m_of t_of κ σSq w k ≠ 0 :=
    fun w => by
      rw [activeInterfPlusNoise_def]
      linarith [sq_nonneg ‖∑ i ∈ Finset.univ.erase (m_of k), H k i * w (κ i (t_of k)) i‖]
  have harg_ne : ∀ w : Fin K → Fin M → ℂ,
      1 + activeSigPow H m_of w k / activeInterfPlusNoise H m_of t_of κ σSq w k ≠ 0 := fun w => by
    have ha : 0 ≤ activeSigPow H m_of w k := by rw [activeSigPow_def]; exact sq_nonneg _
    have hb : 0 < activeInterfPlusNoise H m_of t_of κ σSq w k := by
      rw [activeInterfPlusNoise_def]
      linarith [sq_nonneg ‖∑ i ∈ Finset.univ.erase (m_of k), H k i * w (κ i (t_of k)) i‖]
    linarith [div_nonneg ha hb.le]
  have hquot : Continuous (fun w : Fin K → Fin M → ℂ =>
      1 + activeSigPow H m_of w k / activeInterfPlusNoise H m_of t_of κ σSq w k) :=
    continuous_const.add
      ((continuous_activeSigPow H m_of k).div
        (continuous_activeInterfPlusNoise H m_of t_of κ σSq k) hb_ne)
  exact (continuous_const.mul (hquot.log harg_ne)).div_const (Real.log 2)

private lemma continuous_powerSurrogate_center {K M : ℕ} (H : Fin K → Fin M → ℂ)
    (m_of : Fin K → Fin M) (w : Fin K → Fin M → ℂ) (k : Fin K) :
    Continuous (fun w₀ : Fin K → Fin M → ℂ =>
      powerSurrogate (H k (m_of k)) (w k (m_of k)) (w₀ k (m_of k))) := by
  have hfun : (fun w₀ : Fin K → Fin M → ℂ =>
        powerSurrogate (H k (m_of k)) (w k (m_of k)) (w₀ k (m_of k))) =
      fun w₀ => ‖H k (m_of k) * w₀ k (m_of k)‖ ^ 2 +
        2 * (((‖H k (m_of k)‖ ^ 2 : ℝ) : ℂ) *
          (star (w₀ k (m_of k)) * (w k (m_of k) - w₀ k (m_of k)))).re := by
    ext w₀; rw [powerSurrogate_def, sigPow_def]
  rw [hfun]
  have hcw : Continuous (fun w₀ : Fin K → Fin M → ℂ => H k (m_of k) * w₀ k (m_of k)) :=
    continuous_const.mul (continuous_coord k (m_of k))
  have hre : Continuous (fun w₀ : Fin K → Fin M → ℂ =>
      (((‖H k (m_of k)‖ ^ 2 : ℝ) : ℂ) *
        (star (w₀ k (m_of k)) * (w k (m_of k) - w₀ k (m_of k)))).re) :=
    Complex.continuous_re.comp (continuous_const.mul
      ((continuous_star.comp (continuous_coord k (m_of k))).mul
        (continuous_const.sub (continuous_coord k (m_of k)))))
  exact ((hcw.norm).pow 2).add (continuous_const.mul hre)

private lemma continuousAt_sqrtPowerSurrogate_center {K M : ℕ} (H : Fin K → Fin M → ℂ)
    (m_of : Fin K → Fin M) (w : Fin K → Fin M → ℂ) (k : Fin K)
    {w₀ : Fin K → Fin M → ℂ} (hH : H k (m_of k) ≠ 0) (hw₀ : w₀ k (m_of k) ≠ 0) :
    ContinuousAt (fun z : Fin K → Fin M → ℂ =>
      sqrtPowerSurrogate (H k (m_of k)) (w k (m_of k)) (z k (m_of k))) w₀ := by
  have hfun' : (fun z : Fin K → Fin M → ℂ =>
        sqrtPowerSurrogate (H k (m_of k)) (w k (m_of k)) (z k (m_of k))) =
      fun z => Real.sqrt (‖H k (m_of k) * z k (m_of k)‖ ^ 2) +
        (((‖H k (m_of k)‖ ^ 2 / Real.sqrt (‖H k (m_of k) * z k (m_of k)‖ ^ 2) : ℝ) : ℂ) *
          (star (z k (m_of k)) * (w k (m_of k) - z k (m_of k)))).re := by
    ext z; rw [sqrtPowerSurrogate_def, sigPow_def]
  rw [hfun']
  have hcw : Continuous (fun z : Fin K → Fin M → ℂ => H k (m_of k) * z k (m_of k)) :=
    continuous_const.mul (continuous_coord k (m_of k))
  have hsq : Continuous (fun z : Fin K → Fin M → ℂ =>
      Real.sqrt (‖H k (m_of k) * z k (m_of k)‖ ^ 2)) :=
    Real.continuous_sqrt.comp ((hcw.norm).pow 2)
  have hden_ne : Real.sqrt (‖H k (m_of k) * w₀ k (m_of k)‖ ^ 2) ≠ 0 := by
    rw [Real.sqrt_sq (norm_nonneg _)]
    exact norm_ne_zero_iff.mpr (mul_ne_zero hH hw₀)
  have hcoef : ContinuousAt (fun z : Fin K → Fin M → ℂ =>
      ((‖H k (m_of k)‖ ^ 2 / Real.sqrt (‖H k (m_of k) * z k (m_of k)‖ ^ 2) : ℝ) : ℂ)) w₀ :=
    Complex.continuous_ofReal.continuousAt.comp
      (continuousAt_const.div hsq.continuousAt hden_ne)
  have hprod : Continuous (fun z : Fin K → Fin M → ℂ =>
      star (z k (m_of k)) * (w k (m_of k) - z k (m_of k))) :=
    (continuous_star.comp (continuous_coord k (m_of k))).mul
      (continuous_const.sub (continuous_coord k (m_of k)))
  exact hsq.continuousAt.add
    (Complex.continuous_re.continuousAt.comp (hcoef.mul hprod.continuousAt))

private lemma continuousAt_finsetSum_kkt {α β : Type*} [TopologicalSpace α]
    (s : Finset β) {f : β → α → ℝ} {a : α} (hf : ∀ b ∈ s, ContinuousAt (f b) a) :
    ContinuousAt (fun x => ∑ b ∈ s, f b x) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | @insert b s hb ih =>
    have hfun : (fun x => ∑ c ∈ insert b s, f c x) =
        fun x => f b x + ∑ c ∈ s, f c x := by
      ext x; exact Finset.sum_insert hb
    rw [hfun]
    exact (hf b (Finset.mem_insert_self b s)).add
      (ih fun c hc => hf c (Finset.mem_insert_of_mem hc))

private lemma continuousAt_powerScaTotalSurrogate_center {K M T : ℕ}
    (H : Fin K → Fin M → ℂ) (m_of : Fin K → Fin M) (t_of : Fin K → Fin T)
    (κ : Fin M → Fin T → Fin K) (hH : ∀ k, H k (m_of k) ≠ 0) {σSq : ℝ} (hσ : 0 < σSq)
    (w : Fin K → Fin M → ℂ) {w₀ : Fin K → Fin M → ℂ} (hw₀ : ∀ k, w₀ k (m_of k) ≠ 0) :
    ContinuousAt (fun z : Fin K → Fin M → ℂ =>
      powerScaTotalSurrogate H m_of t_of κ σSq w z) w₀ := by
  have hfun : (fun z : Fin K → Fin M → ℂ => powerScaTotalSurrogate H m_of t_of κ σSq w z) =
      fun z =>
        (∑ k : Fin K,
          ((1 / (T : ℝ)) * (Real.log (1 + activeSigPow H m_of z k /
              activeInterfPlusNoise H m_of t_of κ σSq z k) / Real.log 2) -
            (activeSigPow H m_of z k / activeInterfPlusNoise H m_of t_of κ σSq z k) /
              ((T : ℝ) * Real.log 2))) +
        (∑ k : Fin K,
          ((1 + activeSigPow H m_of z k / activeInterfPlusNoise H m_of t_of κ σSq z k) /
            ((T : ℝ) * Real.log 2)) *
          (2 * (Real.sqrt (activeSigPow H m_of z k) /
              (activeSigPow H m_of z k + activeInterfPlusNoise H m_of t_of κ σSq z k)) *
            sqrtPowerSurrogate (H k (m_of k)) (w k (m_of k)) (z k (m_of k)) -
            (Real.sqrt (activeSigPow H m_of z k) /
              (activeSigPow H m_of z k + activeInterfPlusNoise H m_of t_of κ σSq z k)) ^ 2 *
              (activeSigPow H m_of w k + activeInterfPlusNoise H m_of t_of κ σSq w k))) := by
    ext z
    rw [powerScaTotalSurrogate_def, powerScaObj_def]
    simp only [Real.logb]
  rw [hfun]
  have hν_cont : ∀ k : Fin K, ContinuousAt
      (fun z : Fin K → Fin M → ℂ =>
        activeSigPow H m_of z k / activeInterfPlusNoise H m_of t_of κ σSq z k) w₀ := fun k => by
    have hb_pos : 0 < activeInterfPlusNoise H m_of t_of κ σSq w₀ k := by
      rw [activeInterfPlusNoise_def]
      linarith [sq_nonneg ‖∑ i ∈ Finset.univ.erase (m_of k), H k i * w₀ (κ i (t_of k)) i‖]
    exact (continuous_activeSigPow H m_of k).continuousAt.div
      (continuous_activeInterfPlusNoise H m_of t_of κ σSq k).continuousAt hb_pos.ne'
  have hy_cont : ∀ k : Fin K, ContinuousAt
      (fun z : Fin K → Fin M → ℂ =>
        Real.sqrt (activeSigPow H m_of z k) /
          (activeSigPow H m_of z k + activeInterfPlusNoise H m_of t_of κ σSq z k)) w₀ := fun k => by
    have ha_nn : 0 ≤ activeSigPow H m_of w₀ k := by rw [activeSigPow_def]; exact sq_nonneg _
    have hb_pos : 0 < activeInterfPlusNoise H m_of t_of κ σSq w₀ k := by
      rw [activeInterfPlusNoise_def]
      linarith [sq_nonneg ‖∑ i ∈ Finset.univ.erase (m_of k), H k i * w₀ (κ i (t_of k)) i‖]
    exact (Real.continuous_sqrt.comp (continuous_activeSigPow H m_of k)).continuousAt.div
      ((continuous_activeSigPow H m_of k).add
        (continuous_activeInterfPlusNoise H m_of t_of κ σSq k)).continuousAt
      (add_pos_of_nonneg_of_pos ha_nn hb_pos).ne'
  refine (continuousAt_finsetSum_kkt _ fun k _ => ?_).add
    (continuousAt_finsetSum_kkt _ fun k _ => ?_)
  · have harg_pos : 0 < 1 + activeSigPow H m_of w₀ k /
        activeInterfPlusNoise H m_of t_of κ σSq w₀ k := by
      have ha_nn : 0 ≤ activeSigPow H m_of w₀ k := by rw [activeSigPow_def]; exact sq_nonneg _
      have hb_pos : 0 < activeInterfPlusNoise H m_of t_of κ σSq w₀ k := by
        rw [activeInterfPlusNoise_def]
        linarith [sq_nonneg ‖∑ i ∈ Finset.univ.erase (m_of k), H k i * w₀ (κ i (t_of k)) i‖]
      linarith [div_nonneg ha_nn hb_pos.le]
    have hlog : ContinuousAt (fun z : Fin K → Fin M → ℂ =>
        Real.log (1 + activeSigPow H m_of z k /
          activeInterfPlusNoise H m_of t_of κ σSq z k)) w₀ :=
      (Real.continuousAt_log harg_pos.ne').tendsto.comp
        (continuousAt_const.add (hν_cont k)).tendsto
    exact (continuousAt_const.mul (hlog.div_const (Real.log 2))).sub
      ((hν_cont k).div_const ((T : ℝ) * Real.log 2))
  · have hc1 : ContinuousAt (fun z : Fin K → Fin M → ℂ =>
        (1 + activeSigPow H m_of z k / activeInterfPlusNoise H m_of t_of κ σSq z k) /
          ((T : ℝ) * Real.log 2)) w₀ :=
      (continuousAt_const.add (hν_cont k)).div_const _
    have hc2 : ContinuousAt (fun z : Fin K → Fin M → ℂ =>
        2 * (Real.sqrt (activeSigPow H m_of z k) /
            (activeSigPow H m_of z k + activeInterfPlusNoise H m_of t_of κ σSq z k)) *
          sqrtPowerSurrogate (H k (m_of k)) (w k (m_of k)) (z k (m_of k))) w₀ :=
      (continuousAt_const.mul (hy_cont k)).mul
        (continuousAt_sqrtPowerSurrogate_center H m_of w k (hH k) (hw₀ k))
    have hc3 : ContinuousAt (fun z : Fin K → Fin M → ℂ =>
        (Real.sqrt (activeSigPow H m_of z k) /
            (activeSigPow H m_of z k + activeInterfPlusNoise H m_of t_of κ σSq z k)) ^ 2 *
          (activeSigPow H m_of w k + activeInterfPlusNoise H m_of t_of κ σSq w k)) w₀ :=
      ((hy_cont k).pow 2).mul continuousAt_const
    exact hc1.mul (hc2.sub hc3)

private lemma continuous_powerScaTotalSurrogate_var {K M T : ℕ}
    (H : Fin K → Fin M → ℂ) (m_of : Fin K → Fin M) (t_of : Fin K → Fin T)
    (κ : Fin M → Fin T → Fin K) (σSq : ℝ) (w₀ : Fin K → Fin M → ℂ) :
    Continuous (fun w : Fin K → Fin M → ℂ =>
      powerScaTotalSurrogate H m_of t_of κ σSq w w₀) := by
  rw [show (fun w => powerScaTotalSurrogate H m_of t_of κ σSq w w₀) =
      fun w => (∑ k : Fin K,
        ((1 / (T : ℝ)) * Real.logb 2 (1 + activeSigPow H m_of w₀ k /
            activeInterfPlusNoise H m_of t_of κ σSq w₀ k) -
          (activeSigPow H m_of w₀ k / activeInterfPlusNoise H m_of t_of κ σSq w₀ k) /
            ((T : ℝ) * Real.log 2))) +
        ∑ k : Fin K,
          ((1 + activeSigPow H m_of w₀ k / activeInterfPlusNoise H m_of t_of κ σSq w₀ k) /
            ((T : ℝ) * Real.log 2)) *
          (2 * (Real.sqrt (activeSigPow H m_of w₀ k) /
              (activeSigPow H m_of w₀ k + activeInterfPlusNoise H m_of t_of κ σSq w₀ k)) *
            sqrtPowerSurrogate (H k (m_of k)) (w k (m_of k)) (w₀ k (m_of k)) -
            (Real.sqrt (activeSigPow H m_of w₀ k) /
              (activeSigPow H m_of w₀ k + activeInterfPlusNoise H m_of t_of κ σSq w₀ k)) ^ 2 *
              (activeSigPow H m_of w k + activeInterfPlusNoise H m_of t_of κ σSq w k)) from by
      ext w; rw [powerScaTotalSurrogate_def, powerScaObj_def]]
  refine continuous_const.add (continuous_finsetSum _ fun k _ => continuous_const.mul ?_)
  have hsqrt_w : Continuous (fun w : Fin K → Fin M → ℂ =>
      sqrtPowerSurrogate (H k (m_of k)) (w k (m_of k)) (w₀ k (m_of k))) := by
    have hfun : (fun w : Fin K → Fin M → ℂ =>
          sqrtPowerSurrogate (H k (m_of k)) (w k (m_of k)) (w₀ k (m_of k))) =
        fun w => Real.sqrt (sigPow (H k (m_of k)) (w₀ k (m_of k))) +
          (((‖H k (m_of k)‖ ^ 2 / Real.sqrt (sigPow (H k (m_of k)) (w₀ k (m_of k))) : ℝ) : ℂ) *
            (star (w₀ k (m_of k)) * (w k (m_of k) - w₀ k (m_of k)))).re := by
      ext w; rw [sqrtPowerSurrogate_def]
    rw [hfun]
    exact continuous_const.add (Complex.continuous_re.comp
      (continuous_const.mul (continuous_const.mul
        ((continuous_coord k (m_of k)).sub continuous_const))))
  exact (continuous_const.mul hsqrt_w).sub
    (continuous_const.mul ((continuous_activeSigPow H m_of k).add
      (continuous_activeInterfPlusNoise H m_of t_of κ σSq k)))

/-- Closedness of the feasible set of `powerAllocNLP` under `0 < σSq`. -/
theorem isClosed_feasibleSet_powerAllocNLP {K M T : ℕ} (H : Fin K → Fin M → ℂ)
    (m_of : Fin K → Fin M) (t_of : Fin K → Fin T) (κ : Fin M → Fin T → Fin K)
    (σSq P R_min : ℝ) :
    IsClosed (powerAllocNLP H m_of t_of κ σSq P R_min).feasibleSet := by
  have hEq : (powerAllocNLP H m_of t_of κ σSq P R_min).feasibleSet =
      ⋂ j : Fin K ⊕ Fin T,
        {w | (0 : ℝ) ≤ (powerAllocNLP H m_of t_of κ σSq P R_min).ineqCon j w} := by
    ext w
    simp only [Optimization.NonlinearProgram.mem_feasibleSet_iff,
      Optimization.NonlinearProgram.isFeasible_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun h => h.2, fun h => ⟨fun e => e.elim, h⟩⟩
  rw [hEq]
  refine isClosed_iInter fun j => isClosed_le continuous_const ?_
  cases j with
  | inl k =>
    exact (continuous_activeSigPow H m_of k).sub
      ((continuous_activeInterfPlusNoise H m_of t_of κ σSq k).mul continuous_const)
  | inr t =>
    exact continuous_const.sub
      (continuous_finsetSum _ fun m _ => ((continuous_coord (κ m t) m).norm).pow 2)

/-- Compactness of the active-coordinate power-budget set: precoding matrices `w` satisfying
`IsPowerBudgetFeasible κ P w` with zero unused off-waveguide entries (`m ≠ m_of k → w k m = 0`)
form a compact subset of `Fin K → Fin M → ℂ`. -/
theorem isCompact_activePowerFeasible {K M T : ℕ} (m_of : Fin K → Fin M) (t_of : Fin K → Fin T)
    (κ : Fin M → Fin T → Fin K) (hκ : ∀ k, κ (m_of k) (t_of k) = k) (P : ℝ) :
    IsCompact {w : Fin K → Fin M → ℂ |
      IsPowerBudgetFeasible κ P w ∧ ∀ k m, m ≠ m_of k → w k m = 0} := by
  have hclosed : IsClosed {w : Fin K → Fin M → ℂ |
      IsPowerBudgetFeasible κ P w ∧ ∀ k m, m ≠ m_of k → w k m = 0} := by
    have hEq : {w : Fin K → Fin M → ℂ |
          IsPowerBudgetFeasible κ P w ∧ ∀ k m, m ≠ m_of k → w k m = 0} =
        (⋂ t : Fin T, {w | ∑ m : Fin M, ‖w (κ m t) m‖ ^ 2 ≤ P}) ∩
        (⋂ (k : Fin K) (m : Fin M) (_ : m ≠ m_of k), {w | w k m = 0}) := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, isPowerBudgetFeasible_def]
    rw [hEq]
    refine (isClosed_iInter fun t => isClosed_le
      (continuous_finsetSum _ fun m _ => ((continuous_coord (κ m t) m).norm).pow 2)
      continuous_const).inter
      (isClosed_iInter fun k => isClosed_iInter fun m => isClosed_iInter fun _ =>
        isClosed_eq (continuous_coord k m) continuous_const)
  have hsub : {w : Fin K → Fin M → ℂ |
        IsPowerBudgetFeasible κ P w ∧ ∀ k m, m ≠ m_of k → w k m = 0} ⊆
      Metric.closedBall (0 : Fin K → Fin M → ℂ) (Real.sqrt P) := by
    intro w ⟨hpow, hzero⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg P)).mpr fun k => ?_
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg P)).mpr fun m => ?_
    by_cases hm : m = m_of k
    · subst hm
      have hsingle := Finset.single_le_sum (fun i _ => sq_nonneg ‖w (κ i (t_of k)) i‖)
        (Finset.mem_univ (m_of k))
      rw [hκ k] at hsingle
      have hsq : ‖w k (m_of k)‖ ^ 2 ≤ P := hsingle.trans (hpow (t_of k))
      calc ‖w k (m_of k)‖ = Real.sqrt (‖w k (m_of k)‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt P := Real.sqrt_le_sqrt hsq
    · rw [hzero k m hm, norm_zero]
      exact Real.sqrt_nonneg P
  exact (isCompact_closedBall (0 : Fin K → Fin M → ℂ) (Real.sqrt P)).of_isClosed_subset hclosed hsub

/-! ### KKT Limit-Point Convergence Theorem (Section III-C.2) -/

/-- **KKT limit-point convergence of fractional power-allocation SCA (Section III-C.2, Alg. 4)**:
Suppose `w : ℕ → Fin K → Fin M → ℂ` solves the convex SCA surrogate subproblem `(54)` optimally at
each iteration starting from a feasible iterate `w 0` with `0 < R_{\min}` and nonvanishing active
channels `H k (m_of k) ≠ 0`. Then:

1. Every iterate `w n` is feasible for Problem `(41)` (`powerAllocNLP`), and the true sum rate
   `powerSumRate` ascends monotonically to a finite limit `L`.
2. Whenever unused off-waveguide coordinates vanish (`∀ n k m, m ≠ m_of k → w n k m = 0`), the
   sequence `w` admits at least one convergent subsequence whose limit `w*` is feasible for
   `powerAllocNLP`.
3. Every cluster/limit point `w*` of `w` (`MapClusterPt w* Filter.atTop w`) is feasible for
   `powerAllocNLP` with `powerSumRate ... w* = L`, and whenever `w*` satisfies Slater's condition
   `IsPowerScaSlater ... w*`, `w*` is a local (in fact global) minimizer of the surrogate program
   `powerScaNLP ... w*`, satisfies `HasMFCQ`, and satisfies the Karush–Kuhn–Tucker optimality
   conditions `∃ μ lam, (powerAllocNLP ...).IsKKTPoint w* μ lam` of the original problem `(41)`. -/
theorem powerSca_iter_optimal_converges_kkt {K M T : ℕ} (hT : 0 < T)
    (H : Fin K → Fin M → ℂ) (m_of : Fin K → Fin M) (t_of : Fin K → Fin T)
    (κ : Fin M → Fin T → Fin K) (hκ : ∀ k, κ (m_of k) (t_of k) = k)
    (hH : ∀ k, H k (m_of k) ≠ 0) {σSq : ℝ} (hσ : 0 < σSq) {P : ℝ} (hP : 0 ≤ P)
    {R_min : ℝ} (hR : 0 < R_min) (w : ℕ → Fin K → Fin M → ℂ)
    (hw0_rate : IsMinRateFeasible H m_of t_of κ σSq R_min (w 0))
    (hw0_pow : IsPowerBudgetFeasible κ P (w 0))
    (hopt : ∀ n : ℕ,
      let ν_n : Fin K → ℝ :=
        fun k => activeSigPow H m_of (w n) k / activeInterfPlusNoise H m_of t_of κ σSq (w n) k
      let y_n : Fin K → ℝ :=
        fun k => Real.sqrt (activeSigPow H m_of (w n) k) /
          (activeSigPow H m_of (w n) k + activeInterfPlusNoise H m_of t_of κ σSq (w n) k)
      IsSurrogateMinRateFeasible H m_of t_of κ σSq R_min (w (n + 1)) (w n) ∧
        IsPowerBudgetFeasible κ P (w (n + 1)) ∧
        ∀ w' : Fin K → Fin M → ℂ,
          IsSurrogateMinRateFeasible H m_of t_of κ σSq R_min w' (w n) →
          IsPowerBudgetFeasible κ P w' →
          powerScaObj H m_of t_of κ σSq w' (w n) ν_n y_n ≤
            powerScaObj H m_of t_of κ σSq (w (n + 1)) (w n) ν_n y_n) :
    (∀ n : ℕ, (powerAllocNLP H m_of t_of κ σSq P R_min).IsFeasible (w n)) ∧
    Monotone (fun n => powerSumRate H m_of t_of κ σSq (w n)) ∧
    ∃ L : ℝ,
      Filter.Tendsto (fun n => powerSumRate H m_of t_of κ σSq (w n)) Filter.atTop (nhds L) ∧
      ((∀ n k m, m ≠ m_of k → w n k m = 0) →
        ∃ wStar : Fin K → Fin M → ℂ,
          (powerAllocNLP H m_of t_of κ σSq P R_min).IsFeasible wStar ∧
          ∃ φ : ℕ → ℕ, StrictMono φ ∧ Filter.Tendsto (w ∘ φ) Filter.atTop (nhds wStar)) ∧
      ∀ wStar : Fin K → Fin M → ℂ, MapClusterPt wStar Filter.atTop w →
        (powerAllocNLP H m_of t_of κ σSq P R_min).IsFeasible wStar ∧
        powerSumRate H m_of t_of κ σSq wStar = L ∧
        (IsPowerScaSlater H m_of t_of κ σSq P R_min wStar →
          (powerAllocNLP H m_of t_of κ σSq P R_min).HasMFCQ wStar ∧
          ∃ (μ : Empty → ℝ) (lam : Fin K ⊕ Fin T → ℝ),
            (powerAllocNLP H m_of t_of κ σSq P R_min).IsKKTPoint wStar μ lam) := by
  have hinv_raw : ∀ n : ℕ,
      IsMinRateFeasible H m_of t_of κ σSq R_min (w n) ∧ IsPowerBudgetFeasible κ P (w n) := by
    intro n
    induction n with
    | zero => exact ⟨hw0_rate, hw0_pow⟩
    | succ n ih =>
      obtain ⟨hsurr, hpow, hmax⟩ := hopt n
      have hw_ne := activeWeight_ne_zero_of_pos_minRate hT H m_of t_of κ hσ hR ih.1
      obtain ⟨hr1, hp1, _⟩ := powerScaStep_of_optimal hT H m_of t_of κ hH hσ P R_min
        hw_ne ih.1 ih.2 hsurr hpow hmax
      exact ⟨hr1, hp1⟩
  have hstep : ∀ n : ℕ,
      let ν_n : Fin K → ℝ :=
        fun k => activeSigPow H m_of (w n) k / activeInterfPlusNoise H m_of t_of κ σSq (w n) k
      let y_n : Fin K → ℝ :=
        fun k => Real.sqrt (activeSigPow H m_of (w n) k) /
          (activeSigPow H m_of (w n) k + activeInterfPlusNoise H m_of t_of κ σSq (w n) k)
      IsSurrogateMinRateFeasible H m_of t_of κ σSq R_min (w (n + 1)) (w n) ∧
        IsPowerBudgetFeasible κ P (w (n + 1)) ∧
        powerScaObj H m_of t_of κ σSq (w n) (w n) ν_n y_n ≤
          powerScaObj H m_of t_of κ σSq (w (n + 1)) (w n) ν_n y_n := fun n => by
    obtain ⟨hsurr, hpow, hmax⟩ := hopt n
    exact ⟨hsurr, hpow,
      hmax (w n) (surrogateMinRateFeasible_self hT H m_of t_of κ hσ R_min (hinv_raw n).1)
        (hinv_raw n).2⟩
  obtain ⟨hinv_pair, hmono, L, hL⟩ :=
    powerSca_iter_converges hT H m_of t_of κ hκ hH hσ hP hR w hw0_rate hw0_pow hstep
  have hinv_nlp : ∀ n : ℕ, (powerAllocNLP H m_of t_of κ σSq P R_min).IsFeasible (w n) := fun n =>
    (isFeasible_powerAllocNLP_iff hT H m_of t_of κ hσ P R_min (w n)).mpr (hinv_pair n)
  refine ⟨hinv_nlp, hmono, L, hL, ?_, ?_⟩
  · intro hzero
    have hmem : ∀ n, w n ∈ {z : Fin K → Fin M → ℂ |
        IsPowerBudgetFeasible κ P z ∧ ∀ k m, m ≠ m_of k → z k m = 0} :=
      fun n => ⟨(hinv_pair n).2, hzero n⟩
    obtain ⟨wStar, _, φ, hφ_mono, hφ_tend⟩ :=
      (isCompact_activePowerFeasible m_of t_of κ hκ P).tendsto_subseq hmem
    have hwStar_feas : (powerAllocNLP H m_of t_of κ σSq P R_min).IsFeasible wStar :=
      (isClosed_feasibleSet_powerAllocNLP H m_of t_of κ σSq P R_min).mem_of_tendsto hφ_tend
        (Filter.Eventually.of_forall fun m => hinv_nlp (φ m))
    exact ⟨wStar, hwStar_feas, φ, hφ_mono, hφ_tend⟩
  · intro wStar hcl
    have hwStar_feas : (powerAllocNLP H m_of t_of κ σSq P R_min).IsFeasible wStar :=
      (isClosed_feasibleSet_powerAllocNLP H m_of t_of κ σSq P R_min).mem_of_mapClusterPt hcl
        (Filter.Eventually.of_forall hinv_nlp)
    have hwStar_pair : IsMinRateFeasible H m_of t_of κ σSq R_min wStar ∧
        IsPowerBudgetFeasible κ P wStar :=
      (isFeasible_powerAllocNLP_iff hT H m_of t_of κ hσ P R_min wStar).mp hwStar_feas
    have hwStar_ne : ∀ k, wStar k (m_of k) ≠ 0 :=
      activeWeight_ne_zero_of_pos_minRate hT H m_of t_of κ hσ hR hwStar_pair.1
    obtain ⟨φ, hφ_mono, hφ_tend⟩ := hcl.tendsto_subseq
    have hval_eq : powerSumRate H m_of t_of κ σSq wStar = L :=
      tendsto_nhds_unique
        ((continuous_powerSumRate H m_of t_of κ hσ).continuousAt.tendsto.comp hφ_tend)
        (hL.comp hφ_mono.tendsto_atTop)
    refine ⟨hwStar_feas, hval_eq, fun hslater => ?_⟩
    have hmfcq_sca : (powerScaNLP H m_of t_of κ σSq P R_min wStar).HasMFCQ wStar :=
      hasMFCQ_powerScaNLP_of_slater H m_of t_of κ σSq P hR.le hslater
    have hmfcq_orig : (powerAllocNLP H m_of t_of κ σSq P R_min).HasMFCQ wStar :=
      hasMFCQ_powerAllocNLP_of_slater hT H m_of t_of κ hH hσ P hR.le hwStar_ne hslater
    obtain ⟨w_s, hws⟩ := hslater
    have hsurr_max : ∀ w' : Fin K → Fin M → ℂ,
        (powerScaNLP H m_of t_of κ σSq P R_min wStar).IsFeasible w' →
        powerScaTotalSurrogate H m_of t_of κ σSq w' wStar ≤
          powerScaTotalSurrogate H m_of t_of κ σSq wStar wStar := by
      intro w' hw'
      have hε_le : ∀ ε : ℝ, 0 < ε → ε < 1 →
          powerScaTotalSurrogate H m_of t_of κ σSq ((1 - ε) • w' + ε • w_s) wStar ≤
            powerScaTotalSurrogate H m_of t_of κ σSq wStar wStar := by
        intro ε hε0 hε1
        set wε : Fin K → Fin M → ℂ := (1 - ε) • w' + ε • w_s
        have hineq_pos : ∀ j : Fin K ⊕ Fin T,
            0 < (powerScaNLP H m_of t_of κ σSq P R_min wStar).ineqCon j wε := fun j => by
          have hconc := concaveOn_powerScaNLP_ineqCon H m_of t_of κ σSq P hR.le wStar j
          have hcv := hconc.2 (Set.mem_univ w') (Set.mem_univ w_s)
            (show (0 : ℝ) ≤ 1 - ε by linarith) hε0.le (by ring)
          have h1 : 0 ≤ (1 - ε) * (powerScaNLP H m_of t_of κ σSq P R_min wStar).ineqCon j w' :=
            mul_nonneg (by linarith) (hw'.2 j)
          have h2 : 0 < ε * (powerScaNLP H m_of t_of κ σSq P R_min wStar).ineqCon j w_s :=
            mul_pos hε0 (hws j)
          simp only [smul_eq_mul] at hcv
          linarith
        have hpow_wε : IsPowerBudgetFeasible κ P wε := fun t => by
          have ht := hineq_pos (Sum.inr t)
          simp only [powerScaNLP_ineqCon_inr] at ht
          linarith
        have hev_surr : ∀ᶠ m in Filter.atTop,
            IsSurrogateMinRateFeasible H m_of t_of κ σSq R_min wε (w (φ m)) := by
          have hk_ev : ∀ k : Fin K, ∀ᶠ m in Filter.atTop,
              0 < powerSurrogate (H k (m_of k)) (wε k (m_of k)) (w (φ m) k (m_of k)) -
                activeInterfPlusNoise H m_of t_of κ σSq wε k * (2 ^ ((T : ℝ) * R_min) - 1) := by
            intro k
            have hcont_k : Continuous (fun z : Fin K → Fin M → ℂ =>
                powerSurrogate (H k (m_of k)) (wε k (m_of k)) (z k (m_of k)) -
                  activeInterfPlusNoise H m_of t_of κ σSq wε k *
                    (2 ^ ((T : ℝ) * R_min) - 1)) :=
              (continuous_powerSurrogate_center H m_of wε k).sub continuous_const
            have htend_k := hcont_k.continuousAt.tendsto.comp hφ_tend
            exact htend_k.eventually (isOpen_Ioi.mem_nhds (hineq_pos (Sum.inl k)))
          filter_upwards [Filter.eventually_all.mpr hk_ev] with m hm k
          linarith [hm k]
        have hle_ev : ∀ᶠ m in Filter.atTop,
            powerScaTotalSurrogate H m_of t_of κ σSq wε (w (φ m)) ≤
              powerSumRate H m_of t_of κ σSq (w (φ m + 1)) := by
          filter_upwards [hev_surr] with m hm
          obtain ⟨_, _, hmax_m⟩ := hopt (φ m)
          have hobj_le := hmax_m wε hm hpow_wε
          have htot_le : powerScaTotalSurrogate H m_of t_of κ σSq wε (w (φ m)) ≤
              powerScaTotalSurrogate H m_of t_of κ σSq (w (φ m + 1)) (w (φ m)) := by
            rw [powerScaTotalSurrogate_def, powerScaTotalSurrogate_def]
            linarith
          have hwφ_ne : ∀ k, w (φ m) k (m_of k) ≠ 0 :=
            activeWeight_ne_zero_of_pos_minRate hT H m_of t_of κ hσ hR (hinv_pair (φ m)).1
          exact htot_le.trans
            (powerScaTotalSurrogate_le hT H m_of t_of κ hH hσ (w (φ m + 1)) (w (φ m)) hwφ_ne)
        have htend_lhs :
            Filter.Tendsto (fun m => powerScaTotalSurrogate H m_of t_of κ σSq wε (w (φ m)))
              Filter.atTop (nhds (powerScaTotalSurrogate H m_of t_of κ σSq wε wStar)) :=
          (continuousAt_powerScaTotalSurrogate_center H m_of t_of κ hH hσ wε hwStar_ne).tendsto.comp
            hφ_tend
        have htend_rhs :
            Filter.Tendsto (fun m => powerSumRate H m_of t_of κ σSq (w (φ m + 1)))
              Filter.atTop (nhds L) :=
          hL.comp ((Filter.tendsto_add_atTop_nat 1).comp hφ_mono.tendsto_atTop)
        have hlim_le : powerScaTotalSurrogate H m_of t_of κ σSq wε wStar ≤ L :=
          le_of_tendsto_of_tendsto htend_lhs htend_rhs hle_ev
        rwa [← hval_eq, ← powerScaTotalSurrogate_self hT H m_of t_of κ hσ wStar] at hlim_le
      have hpath : Filter.Tendsto (fun ε : ℝ => (1 - ε) • w' + ε • w_s)
          (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds w') := by
        have h1 : Filter.Tendsto (fun ε : ℝ => (1 - ε) • w' + ε • w_s)
            (nhds (0 : ℝ)) (nhds ((1 - (0 : ℝ)) • w' + (0 : ℝ) • w_s)) :=
          ((continuous_const.sub continuous_id).smul continuous_const).add
            (continuous_id.smul continuous_const) |>.continuousAt.tendsto
        simpa using h1.mono_left nhdsWithin_le_nhds
      have hsurr_tend : Filter.Tendsto
          (fun ε : ℝ => powerScaTotalSurrogate H m_of t_of κ σSq ((1 - ε) • w' + ε • w_s) wStar)
          (nhdsWithin (0 : ℝ) (Set.Ioi 0))
          (nhds (powerScaTotalSurrogate H m_of t_of κ σSq w' wStar)) :=
        (continuous_powerScaTotalSurrogate_var H m_of t_of κ σSq wStar).continuousAt.tendsto.comp
          hpath
      refine le_of_tendsto hsurr_tend ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
      exact hε_le ε hε.1 hε.2
    have hwStar_sca_feas : (powerScaNLP H m_of t_of κ σSq P R_min wStar).IsFeasible wStar :=
      (isFeasible_powerScaNLP_iff H m_of t_of κ σSq P R_min wStar wStar).mpr
        ⟨surrogateMinRateFeasible_self hT H m_of t_of κ hσ R_min hwStar_pair.1, hwStar_pair.2⟩
    have hlocal_min : IsLocalMinOn (powerScaNLP H m_of t_of κ σSq P R_min wStar).obj
        (powerScaNLP H m_of t_of κ σSq P R_min wStar).feasibleSet wStar := by
      have hmin : IsMinOn (powerScaNLP H m_of t_of κ σSq P R_min wStar).obj
          (powerScaNLP H m_of t_of κ σSq P R_min wStar).feasibleSet wStar := fun w' hw' => by
        simp only [powerScaNLP_obj, neg_le_neg_iff]
        exact hsurr_max w' hw'
      exact hmin.isLocalMinOn
    have hobj_diff : DifferentiableAt ℝ
        (powerScaNLP H m_of t_of κ σSq P R_min wStar).obj wStar := by
      obtain ⟨_, _, h2⟩ :=
        hasFDerivAt_powerScaTotalSurrogate_eq hT H m_of t_of κ hH hσ wStar hwStar_ne
      exact h2.neg.differentiableAt
    obtain ⟨μ, lam, hkkt_sca⟩ :=
      (powerScaNLP H m_of t_of κ σSq P R_min wStar).exists_isKKTPoint_of_isLocalMinOn_hasMFCQ
        hwStar_sca_feas hlocal_min hobj_diff (fun e => e.elim)
        (fun j => differentiableAt_powerScaNLP_ineqCon H m_of t_of κ σSq P R_min wStar j)
        hmfcq_sca
    obtain ⟨hval_eq_j, hfderiv_obj, hfderiv_j⟩ :=
      fderiv_powerAllocNLP_eq_powerScaNLP hT H m_of t_of κ hH hσ P R_min hwStar_ne
    refine ⟨hmfcq_orig, μ, lam, ?_⟩
    rw [Optimization.NonlinearProgram.isKKTPoint_iff] at hkkt_sca ⊢
    refine ⟨hwStar_feas, hkkt_sca.2.1, fun j => ?_, ?_⟩
    · rw [hval_eq_j j]; exact hkkt_sca.2.2.1 j
    · have hsum_eq : ∑ j : Fin K ⊕ Fin T,
          lam j • fderiv ℝ ((powerAllocNLP H m_of t_of κ σSq P R_min).ineqCon j) wStar =
          ∑ j : Fin K ⊕ Fin T,
          lam j • fderiv ℝ ((powerScaNLP H m_of t_of κ σSq P R_min wStar).ineqCon j) wStar :=
        Finset.sum_congr rfl fun j _ => by rw [hfderiv_j j]
      rw [hfderiv_obj, hsum_eq]
      exact hkkt_sca.2.2.2

/-! ### Non-Vacuous Intended-Domain Slater + MFCQ + KKT Witness -/

/-- Non-vacuous intended-domain witness verifying joint satisfiability of `IsPowerScaSlater`,
`HasMFCQ`, and `powerSca_iter_optimal_converges_kkt` on an arbitrary `PassGeometry` `g` (in
particular `benchmarkPassGeometry`), with strictly positive minimum rate `0 < R_{\min}`,
nonvanishing channels built from `losChannelVec`, and a Slater interior point. -/
theorem passGeometry_powerAllocNLP_slater_kkt_witness (g : PassGeometry) :
    ∃ (m_of : Fin (g.T * g.M) → Fin g.M) (t_of : Fin (g.T * g.M) → Fin g.T)
      (κ : Fin g.M → Fin g.T → Fin (g.T * g.M)) (H : Fin (g.T * g.M) → Fin g.M → ℂ)
      (R_min : ℝ) (w₀ : Fin (g.T * g.M) → Fin g.M → ℂ),
      0 < R_min ∧
      (∀ k, κ (m_of k) (t_of k) = k) ∧
      (∀ k, H k (m_of k) ≠ 0) ∧
      (powerAllocNLP H m_of t_of κ 1 ((g.M : ℝ) + 1) R_min).IsFeasible w₀ ∧
      IsPowerScaSlater H m_of t_of κ 1 ((g.M : ℝ) + 1) R_min w₀ ∧
      (powerAllocNLP H m_of t_of κ 1 ((g.M : ℝ) + 1) R_min).HasMFCQ w₀ := by
  obtain ⟨m_of, t_of, κ, H, w₀, hκ, hH, hw₀, _, hpow⟩ :=
    passGeometry_power_allocation_witness g
  have hK_pos : 0 < g.T * g.M := Nat.mul_pos g.hT g.hM
  have hrate_pos : ∀ k : Fin (g.T * g.M),
      0 < powerUserRate g.T (activeSigPow H m_of w₀ k)
        (activeInterfPlusNoise H m_of t_of κ 1 w₀ k) := fun k => by
    rw [powerUserRate_def]
    refine mul_pos (div_pos one_pos (Nat.cast_pos.mpr g.hT)) (Real.logb_pos (by norm_num) ?_)
    have ha : 0 < activeSigPow H m_of w₀ k := by
      rw [activeSigPow_def]
      exact sq_pos_of_pos (norm_pos_iff.mpr (mul_ne_zero (hH k) (hw₀ k)))
    have hb : 0 < activeInterfPlusNoise H m_of t_of κ 1 w₀ k := by
      rw [activeInterfPlusNoise_def]
      linarith [sq_nonneg ‖∑ i ∈ Finset.univ.erase (m_of k), H k i * w₀ (κ i (t_of k)) i‖]
    linarith [div_pos ha hb]
  let rMin : ℝ := Finset.univ.inf' ⟨⟨0, hK_pos⟩, Finset.mem_univ _⟩ fun k =>
    powerUserRate g.T (activeSigPow H m_of w₀ k) (activeInterfPlusNoise H m_of t_of κ 1 w₀ k)
  have hrMin_pos : 0 < rMin :=
    (Finset.lt_inf'_iff ⟨⟨0, hK_pos⟩, Finset.mem_univ _⟩).mpr fun k _ => hrate_pos k
  let R_min : ℝ := rMin / 2
  have hR_pos : 0 < R_min := by positivity
  have hstrict_rate : ∀ k : Fin (g.T * g.M),
      R_min < powerUserRate g.T (activeSigPow H m_of w₀ k)
        (activeInterfPlusNoise H m_of t_of κ 1 w₀ k) := fun k => by
    have hle : rMin ≤ powerUserRate g.T (activeSigPow H m_of w₀ k)
        (activeInterfPlusNoise H m_of t_of κ 1 w₀ k) :=
      Finset.inf'_le _ (Finset.mem_univ k)
    have hhalf : R_min < rMin := by dsimp only [R_min]; linarith
    exact lt_of_lt_of_le hhalf hle
  have hpow_strict : ∀ t : Fin g.T, ∑ m : Fin g.M, ‖w₀ (κ m t) m‖ ^ 2 < (g.M : ℝ) + 1 :=
    fun t => by linarith [hpow t]
  have hslater : IsPowerScaSlater H m_of t_of κ 1 ((g.M : ℝ) + 1) R_min w₀ := by
    refine ⟨w₀, fun j => ?_⟩
    cases j with
    | inl k =>
      simp only [powerScaNLP_ineqCon_inl, powerSurrogate_self]
      have ha_nn : 0 ≤ activeSigPow H m_of w₀ k := by rw [activeSigPow_def]; exact sq_nonneg _
      have hb_pos : 0 < activeInterfPlusNoise H m_of t_of κ 1 w₀ k := by
        rw [activeInterfPlusNoise_def]
        linarith [sq_nonneg ‖∑ i ∈ Finset.univ.erase (m_of k), H k i * w₀ (κ i (t_of k)) i‖]
      have hlt_log : (g.T : ℝ) * R_min <
          Real.logb 2 (1 + activeSigPow H m_of w₀ k /
            activeInterfPlusNoise H m_of t_of κ 1 w₀ k) := by
        have hk := hstrict_rate k
        rw [powerUserRate_def, one_div] at hk
        have hT_pos : (0 : ℝ) < g.T := Nat.cast_pos.mpr g.hT
        calc (g.T : ℝ) * R_min < (g.T : ℝ) * ((g.T : ℝ)⁻¹ * Real.logb 2
              (1 + activeSigPow H m_of w₀ k / activeInterfPlusNoise H m_of t_of κ 1 w₀ k)) :=
            mul_lt_mul_of_pos_left hk hT_pos
          _ = Real.logb 2 (1 + activeSigPow H m_of w₀ k /
              activeInterfPlusNoise H m_of t_of κ 1 w₀ k) := by field_simp [hT_pos.ne']
      have hpow_lt : (2 : ℝ) ^ ((g.T : ℝ) * R_min) <
          1 + activeSigPow H m_of w₀ k / activeInterfPlusNoise H m_of t_of κ 1 w₀ k := by
        have h1 : 0 < 1 + activeSigPow H m_of w₀ k /
            activeInterfPlusNoise H m_of t_of κ 1 w₀ k := by
          linarith [div_nonneg ha_nn hb_pos.le]
        rw [← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) h1]
        exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hlt_log
      have hmul : activeInterfPlusNoise H m_of t_of κ 1 w₀ k *
            (2 ^ ((g.T : ℝ) * R_min) - 1) < activeSigPow H m_of w₀ k := by
        have hdiv : (2 : ℝ) ^ ((g.T : ℝ) * R_min) - 1 <
            activeSigPow H m_of w₀ k / activeInterfPlusNoise H m_of t_of κ 1 w₀ k := by linarith
        have hmul' := mul_lt_mul_of_pos_left hdiv hb_pos
        rwa [mul_div_cancel₀ _ hb_pos.ne'] at hmul'
      have hsig : sigPow (H k (m_of k)) (w₀ k (m_of k)) = activeSigPow H m_of w₀ k := by
        rw [sigPow_def, activeSigPow_def]
      linarith
    | inr t =>
      simp only [powerScaNLP_ineqCon_inr]
      linarith [hpow_strict t]
  have hfeas : (powerAllocNLP H m_of t_of κ 1 ((g.M : ℝ) + 1) R_min).IsFeasible w₀ :=
    (isFeasible_powerAllocNLP_iff g.hT H m_of t_of κ one_pos ((g.M : ℝ) + 1) R_min w₀).mpr
      ⟨fun k => (hstrict_rate k).le, fun t => (hpow_strict t).le⟩
  exact ⟨m_of, t_of, κ, H, R_min, w₀, hR_pos, hκ, hH, hfeas, hslater,
    hasMFCQ_powerAllocNLP_of_slater g.hT H m_of t_of κ hH one_pos ((g.M : ℝ) + 1) hR_pos.le
      hw₀ hslater⟩

end Papers.arxiv_2605_29627
