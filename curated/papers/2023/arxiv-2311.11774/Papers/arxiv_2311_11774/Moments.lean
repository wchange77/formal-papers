/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ioannis Markou, "A simple consensus model
   for an increasing population of agents with i.i.d incoming opinions", arXiv:2311.11774,
   https://arxiv.org/abs/2311.11774, DOI: https://doi.org/10.1016/j.spl.2024.110345. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2311_11774.Model

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Independence.Integration

/-!
# Macroscopic Moments, Jump Formulas, and Mean-Square Moment Asymptotics

Continuous-time interval calculus, arrival jump formulas, closed-form evolution identities,
first-moment mean-square convergence, and $L^1$ domination bounds for the macroscopic moments
$m_0(s)$, $m_1(s)$, and $m_2(s)$ in Section 3.1 of Ioannis Markou, *A simple consensus model for an
increasing population of agents with i.i.d incoming opinions* (`arXiv:2311.11774`), formalized in
Lean under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2311_11774.moment0_eq_one`, `Papers.arxiv_2311_11774.moment1_eq_of_mem_Ico`,
  `Papers.arxiv_2311_11774.moment2_eq_of_mem_Ico`,
  `Papers.arxiv_2311_11774.dissipation_eq_of_mem_Ico`: interval representations on
  $[t_k, t_{k+1})$.
* `Papers.arxiv_2311_11774.continuousOn_moment1`,
  `Papers.arxiv_2311_11774.continuousOn_moment2`,
  `Papers.arxiv_2311_11774.continuousOn_dissipation`: continuity of the fixed-population moment
  and dissipation formulas on $[t_k, t_{k+1}]$.
* `Papers.arxiv_2311_11774.hasDerivAt_moment1`, `Papers.arxiv_2311_11774.hasDerivAt_moment2`:
  interior derivatives $\dot{m}_1(s) = 0$ and $\dot{m}_2(s) = D(s)$ on $(t_k, t_{k+1})$.
* `Papers.arxiv_2311_11774.tendsto_moment1_nhdsLT`, `Papers.arxiv_2311_11774.jump_moment1`:
  left limit and jump formula `\eqref{eq:m_1_jump_formula}` for $m_1$ at $t_k$ ($k \ge 1$).
* `Papers.arxiv_2311_11774.tendsto_moment2_nhdsLT`, `Papers.arxiv_2311_11774.jumpAt_moment2`:
  left limit and jump formula `\eqref{eq:m_2_jump_formula}` for $m_2$ at $t_k$ ($k \ge 1$).
* `Papers.arxiv_2311_11774.proposition_1`, `Papers.arxiv_2311_11774.moment1_eq_of_mem_Ico_sum`,
  `Papers.arxiv_2311_11774.moment2_eq_of_mem_Ico_sum`: closed-form representations of $m_0$,
  $m_1$, and $m_2$ (Proposition 1, ).
* `Papers.arxiv_2311_11774.corollary_1_centered_sq`,
  `Papers.arxiv_2311_11774.corollary_1_norm_sq`,
  `Papers.arxiv_2311_11774.tendsto_integral_moment1_sub_mean_sq_zero`: exact second-moment
  formulas for $m_1(s) - m$ and $m_1(s)$ and convergence $\mathbb{E}[\|m_1(s) - m\|^2] \to 0$
  (Corollary 1).
* `Papers.arxiv_2311_11774.moment2_le_initial_plus_incoming`,
  `Papers.arxiv_2311_11774.integrable_moment2`,
  `Papers.arxiv_2311_11774.integrable_varianceFunctional`,
  `Papers.arxiv_2311_11774.integrable_meanSquareErrorToMean`: pathwise upper bound and
  $\mathbb{P}$-integrability of $m_2(s)$, $\mathcal{V}(\{x(s)\})$, and mean-square error.

## Source correspondence

Compiled source:
`A_discrete_Opinion_model_for_increasing_population.tex`
(`arXiv:2311.11774`, Section 3.1, lines 117–150):
- Lines 120–124: `moment0_eq_one`, `moment1_eq_of_mem_Ico`, `moment2_eq_of_mem_Ico`,
  `dissipation_eq_of_mem_Ico`, `continuousOn_moment1`, `continuousOn_moment2`,
  `continuousOn_dissipation`, `hasDerivAt_moment1`, `hasDerivAt_moment2`.
-  (lines 133–138): `tendsto_moment1_nhdsLT`, `jump_moment1`.
-  (lines 140–144): `tendsto_moment2_nhdsLT`, `jumpAt_moment2`.
-  (lines 125–128): `proposition_1`, `moment1_eq_of_mem_Ico_sum`,
  `moment2_eq_of_mem_Ico_sum`.
- Corollary 1 (lines 147–149): `corollary_1_centered_sq`, `corollary_1_norm_sq`,
  `tendsto_integral_moment1_sub_mean_sq_zero`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2311_11774

/-! ### 1. Interval Formulas, Continuity, and Derivatives of Moments -/

section IntervalCalculus

variable {d : ℕ} {Ω : Type*}

/-- Zeroth moment $m_0(s) = 1$ for every $s \in \mathbb{R}$ when $N_0 \ge 1$
(Proposition 1(i), ). -/
theorem moment0_eq_one {N₀ : ℕ} (hN₀ : 1 ≤ N₀) (t : ℕ → ℝ) (s : ℝ) :
    moment0 N₀ t s = 1 := by
  rw [moment0_def, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc, Nat.add_sub_cancel]
  have hpos : (0 : ℝ) < (population N₀ t s : ℝ) := Nat.cast_pos.mpr (population_pos hN₀ t s)
  exact one_div_mul_cancel hpos.ne'

/-- On $[t_k, t_{k+1})$, `moment1` reduces to the fixed-population average over
$1, \dots, N_0 + k$. -/
theorem moment1_eq_of_mem_Ico {N₀ : ℕ} {t : ℕ → ℝ} (ht : ODE.IsImpulsiveGrid t)
    {x : ℕ → Ω → ℝ → EuclideanSpace ℝ (Fin d)} {ω : Ω} {k : ℕ} {s : ℝ}
    (hs : s ∈ Set.Ico (t k) (t (k + 1))) :
    moment1 N₀ t x ω s = (1 / (N₀ + k : ℝ)) • ∑ j ∈ Finset.Icc 1 (N₀ + k), x j ω s := by
  rw [moment1_def, population_eq_of_mem_Ico ht hs, Nat.cast_add]

/-- On $[t_k, t_{k+1})$, `moment2` reduces to the fixed-population second moment over
$1, \dots, N_0 + k$. -/
theorem moment2_eq_of_mem_Ico {N₀ : ℕ} {t : ℕ → ℝ} (ht : ODE.IsImpulsiveGrid t)
    {x : ℕ → Ω → ℝ → EuclideanSpace ℝ (Fin d)} {ω : Ω} {k : ℕ} {s : ℝ}
    (hs : s ∈ Set.Ico (t k) (t (k + 1))) :
    moment2 N₀ t x ω s =
      (1 / (N₀ + k : ℝ)) * ∑ j ∈ Finset.Icc 1 (N₀ + k), ‖x j ω s‖ ^ 2 := by
  rw [moment2_def, population_eq_of_mem_Ico ht hs, Nat.cast_add]

/-- On $[t_k, t_{k+1})$, `dissipation` reduces to the fixed-population double sum over
$1, \dots, N_0 + k$ (Section 3.1, line 121). -/
theorem dissipation_eq_of_mem_Ico {N₀ : ℕ} {t : ℕ → ℝ} (ht : ODE.IsImpulsiveGrid t)
    {ψ : ℝ → ℝ} {x : ℕ → Ω → ℝ → EuclideanSpace ℝ (Fin d)} {ω : Ω} {k : ℕ} {s : ℝ}
    (hs : s ∈ Set.Ico (t k) (t (k + 1))) :
    dissipation N₀ t ψ x ω s =
      -(1 / ((N₀ + k : ℝ) ^ 2)) *
        ∑ i ∈ Finset.Icc 1 (N₀ + k), ∑ j ∈ Finset.Icc 1 (N₀ + k),
          ψ ‖x j ω s - x i ω s‖ * ‖x j ω s - x i ω s‖ ^ 2 := by
  rw [dissipation_def, population_eq_of_mem_Ico ht hs, Nat.cast_add]

private lemma continuousOn_sum_finset {ι E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] (s : Finset ι) {f : ι → ℝ → E} {D : Set ℝ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) D) :
    ContinuousOn (fun u ↦ ∑ i ∈ s, f i u) D := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuousOn_const
  | @insert a s ha ih =>
    have hfun : (fun u ↦ ∑ i ∈ insert a s, f i u) = fun u ↦ f a u + ∑ i ∈ s, f i u := by
      ext u; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Continuity of the fixed-population first moment on $[t_k, t_{k+1}]$. -/
theorem continuousOn_moment1 {N₀ : ℕ} {t : ℕ → ℝ} {ψ : ℝ → ℝ}
    {x₀ : ℕ → EuclideanSpace ℝ (Fin d)} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {x : ℕ → Ω → ℝ → EuclideanSpace ℝ (Fin d)} (hx : IsClassicalSolution N₀ t ψ x₀ X x)
    (ω : Ω) (k : ℕ) :
    ContinuousOn (fun s ↦ (1 / (N₀ + k : ℝ)) • ∑ j ∈ Finset.Icc 1 (N₀ + k), x j ω s)
      (Set.Icc (t k) (t (k + 1))) :=
  (continuousOn_sum_finset _ fun j hj ↦ (hx ω).2.2.1 k j hj).const_smul (1 / (N₀ + k : ℝ))

/-- Continuity of the fixed-population second moment on $[t_k, t_{k+1}]$. -/
theorem continuousOn_moment2 {N₀ : ℕ} {t : ℕ → ℝ} {ψ : ℝ → ℝ}
    {x₀ : ℕ → EuclideanSpace ℝ (Fin d)} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {x : ℕ → Ω → ℝ → EuclideanSpace ℝ (Fin d)} (hx : IsClassicalSolution N₀ t ψ x₀ X x)
    (ω : Ω) (k : ℕ) :
    ContinuousOn (fun s ↦ (1 / (N₀ + k : ℝ)) * ∑ j ∈ Finset.Icc 1 (N₀ + k), ‖x j ω s‖ ^ 2)
      (Set.Icc (t k) (t (k + 1))) :=
  (continuousOn_sum_finset _ fun j hj ↦ ((hx ω).2.2.1 k j hj).norm.pow 2).const_mul _

/-- Continuity of the fixed-population dissipation on $[t_k, t_{k+1}]$. -/
theorem continuousOn_dissipation {N₀ : ℕ} {t : ℕ → ℝ} {ψ : ℝ → ℝ} {ψ_min ψ_max : ℝ}
    (hψ : IsLipschitzBoundedWeight ψ ψ_min ψ_max)
    {x₀ : ℕ → EuclideanSpace ℝ (Fin d)} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {x : ℕ → Ω → ℝ → EuclideanSpace ℝ (Fin d)} (hx : IsClassicalSolution N₀ t ψ x₀ X x)
    (ω : Ω) (k : ℕ) :
    ContinuousOn
      (fun s ↦ -(1 / ((N₀ + k : ℝ) ^ 2)) *
        ∑ i ∈ Finset.Icc 1 (N₀ + k), ∑ j ∈ Finset.Icc 1 (N₀ + k),
          ψ ‖x j ω s - x i ω s‖ * ‖x j ω s - x i ω s‖ ^ 2)
      (Set.Icc (t k) (t (k + 1))) := by
  obtain ⟨_, _, K, hK⟩ := hψ
  refine ContinuousOn.const_mul ?_ _
  refine continuousOn_sum_finset _ fun i hi ↦ continuousOn_sum_finset _ fun j hj ↦ ?_
  have hdiff : ContinuousOn (fun s ↦ x j ω s - x i ω s) (Set.Icc (t k) (t (k + 1))) :=
    ((hx ω).2.2.1 k j hj).sub ((hx ω).2.2.1 k i hi)
  have hnorm : ContinuousOn (fun s ↦ ‖x j ω s - x i ω s‖) (Set.Icc (t k) (t (k + 1))) :=
    hdiff.norm
  have hpsi : ContinuousOn (fun s ↦ ψ ‖x j ω s - x i ω s‖) (Set.Icc (t k) (t (k + 1))) :=
    hK.continuousOn.comp hnorm fun _ _ ↦ norm_nonneg _
  exact hpsi.mul (hnorm.pow 2)

/-- Right-continuity of `moment1` at `t k` within `[t k, ∞)`. -/
theorem continuousWithinAt_moment1_Ici {N₀ : ℕ} {t : ℕ → ℝ} (ht : ODE.IsImpulsiveGrid t)
    {ψ : ℝ → ℝ} {x₀ : ℕ → EuclideanSpace ℝ (Fin d)} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {x : ℕ → Ω → ℝ → EuclideanSpace ℝ (Fin d)} (hx : IsClassicalSolution N₀ t ψ x₀ X x)
    (ω : Ω) (k : ℕ) :
    ContinuousWithinAt (moment1 N₀ t x ω) (Set.Ici (t k)) (t k) := by
  have hcont : ContinuousWithinAt
      (fun s ↦ (1 / (N₀ + k : ℝ)) • ∑ j ∈ Finset.Icc 1 (N₀ + k), x j ω s)
      (Set.Ici (t k)) (t k) :=
    ((continuousOn_moment1 hx ω k).continuousWithinAt
      ⟨le_rfl, (ht.lt_succ k).le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE (ht.lt_succ k))
  refine hcont.congr_of_eventuallyEq ?_
    (moment1_eq_of_mem_Ico ht ⟨le_rfl, ht.lt_succ k⟩)
  filter_upwards [Ico_mem_nhdsGE (ht.lt_succ k)] with s hs
  exact moment1_eq_of_mem_Ico ht hs

/-- Right-continuity of `moment2` at `t k` within `[t k, ∞)`. -/
theorem continuousWithinAt_moment2_Ici {N₀ : ℕ} {t : ℕ → ℝ} (ht : ODE.IsImpulsiveGrid t)
    {ψ : ℝ → ℝ} {x₀ : ℕ → EuclideanSpace ℝ (Fin d)} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {x : ℕ → Ω → ℝ → EuclideanSpace ℝ (Fin d)} (hx : IsClassicalSolution N₀ t ψ x₀ X x)
    (ω : Ω) (k : ℕ) :
    ContinuousWithinAt (moment2 N₀ t x ω) (Set.Ici (t k)) (t k) := by
  have hcont : ContinuousWithinAt
      (fun s ↦ (1 / (N₀ + k : ℝ)) * ∑ j ∈ Finset.Icc 1 (N₀ + k), ‖x j ω s‖ ^ 2)
      (Set.Ici (t k)) (t k) :=
    ((continuousOn_moment2 hx ω k).continuousWithinAt
      ⟨le_rfl, (ht.lt_succ k).le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE (ht.lt_succ k))
  refine hcont.congr_of_eventuallyEq ?_
    (moment2_eq_of_mem_Ico ht ⟨le_rfl, ht.lt_succ k⟩)
  filter_upwards [Ico_mem_nhdsGE (ht.lt_succ k)] with s hs
  exact moment2_eq_of_mem_Ico ht hs

private lemma fixed_moment1_hasDerivAt {N₀ : ℕ} {t : ℕ → ℝ} (ht : ODE.IsImpulsiveGrid t)
    {ψ : ℝ → ℝ} {x₀ : ℕ → EuclideanSpace ℝ (Fin d)} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {x : ℕ → Ω → ℝ → EuclideanSpace ℝ (Fin d)} (hx : IsClassicalSolution N₀ t ψ x₀ X x)
    (ω : Ω) (k : ℕ) {s : ℝ} (hs : s ∈ Set.Ioo (t k) (t (k + 1))) :
    HasDerivAt (fun u ↦ (1 / (N₀ + k : ℝ)) • ∑ j ∈ Finset.Icc 1 (N₀ + k), x j ω u) 0 s := by
  have hpop : population N₀ t s = N₀ + k := population_eq_of_mem_Ico ht ⟨hs.1.le, hs.2⟩
  have hsum : HasDerivAt (fun u ↦ ∑ i ∈ Finset.Icc 1 (N₀ + k), x i ω u)
      (∑ i ∈ Finset.Icc 1 (N₀ + k),
        (1 / (N₀ + k : ℝ)) • ∑ j ∈ Finset.Icc 1 (N₀ + k),
          ψ ‖x j ω s - x i ω s‖ • (x j ω s - x i ω s)) s := by
    refine HasDerivAt.fun_sum fun i hi ↦ ?_
    have hi' : i ∈ Finset.Icc 1 (population N₀ t s) := hpop ▸ hi
    have hxi := (hx ω).2.2.2 k s hs i hi'
    rwa [hpop, Nat.cast_add] at hxi
  have hzero :
      (∑ i ∈ Finset.Icc 1 (N₀ + k), ∑ j ∈ Finset.Icc 1 (N₀ + k),
        ψ ‖x j ω s - x i ω s‖ • (x j ω s - x i ω s)) = 0 := by
    set S : EuclideanSpace ℝ (Fin d) :=
      ∑ i ∈ Finset.Icc 1 (N₀ + k), ∑ j ∈ Finset.Icc 1 (N₀ + k),
        ψ ‖x j ω s - x i ω s‖ • (x j ω s - x i ω s)
    have hneg : S = -S := by
      calc S
          = ∑ j ∈ Finset.Icc 1 (N₀ + k), ∑ i ∈ Finset.Icc 1 (N₀ + k),
              ψ ‖x j ω s - x i ω s‖ • (x j ω s - x i ω s) := Finset.sum_comm
        _ = ∑ i ∈ Finset.Icc 1 (N₀ + k), ∑ j ∈ Finset.Icc 1 (N₀ + k),
              -(ψ ‖x j ω s - x i ω s‖ • (x j ω s - x i ω s)) := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            rw [norm_sub_rev, ← neg_sub (x j ω s) (x i ω s), smul_neg]
        _ = -S := by simp [S, Finset.sum_neg_distrib]
    have h2 : (2 : ℝ) • S = 0 := by
      rw [two_smul]
      nth_rw 2 [hneg]
      exact add_neg_cancel S
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  have hd := hsum.const_smul (1 / (N₀ + k : ℝ))
  have hval :
      (1 / (N₀ + k : ℝ)) •
        (∑ i ∈ Finset.Icc 1 (N₀ + k),
          (1 / (N₀ + k : ℝ)) • ∑ j ∈ Finset.Icc 1 (N₀ + k),
            ψ ‖x j ω s - x i ω s‖ • (x j ω s - x i ω s)) = 0 := by
    rw [← Finset.smul_sum, hzero, smul_zero, smul_zero]
  rwa [hval] at hd

/-- Conservation of the first moment on interior intervals: $\dot{m}_1(s) = 0$ for
$s \in (t_k, t_{k+1})$ (Section 3.1, line 120). -/
theorem hasDerivAt_moment1 {N₀ : ℕ} {t : ℕ → ℝ} (ht : ODE.IsImpulsiveGrid t)
    {ψ : ℝ → ℝ} {x₀ : ℕ → EuclideanSpace ℝ (Fin d)} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {x : ℕ → Ω → ℝ → EuclideanSpace ℝ (Fin d)} (hx : IsClassicalSolution N₀ t ψ x₀ X x)
    (ω : Ω) (k : ℕ) {s : ℝ} (hs : s ∈ Set.Ioo (t k) (t (k + 1))) :
    HasDerivAt (moment1 N₀ t x ω) 0 s := by
  refine (fixed_moment1_hasDerivAt ht hx ω k hs).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hs] with u hu
  exact moment1_eq_of_mem_Ico ht ⟨hu.1.le, hu.2⟩

private lemma fixed_moment2_hasDerivAt {N₀ : ℕ} (hN₀ : 1 ≤ N₀) {t : ℕ → ℝ}
    (ht : ODE.IsImpulsiveGrid t)
    {ψ : ℝ → ℝ} {x₀ : ℕ → EuclideanSpace ℝ (Fin d)} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {x : ℕ → Ω → ℝ → EuclideanSpace ℝ (Fin d)} (hx : IsClassicalSolution N₀ t ψ x₀ X x)
    (ω : Ω) (k : ℕ) {s : ℝ} (hs : s ∈ Set.Ioo (t k) (t (k + 1))) :
    HasDerivAt (fun u ↦ (1 / (N₀ + k : ℝ)) * ∑ j ∈ Finset.Icc 1 (N₀ + k), ‖x j ω u‖ ^ 2)
      (-(1 / ((N₀ + k : ℝ) ^ 2)) *
        ∑ i ∈ Finset.Icc 1 (N₀ + k), ∑ j ∈ Finset.Icc 1 (N₀ + k),
          ψ ‖x j ω s - x i ω s‖ * ‖x j ω s - x i ω s‖ ^ 2) s := by
  have hpop : population N₀ t s = N₀ + k := population_eq_of_mem_Ico ht ⟨hs.1.le, hs.2⟩
  have hNpos : (0 : ℝ) < (N₀ + k : ℝ) := by positivity
  have hterm : ∀ i ∈ Finset.Icc 1 (N₀ + k),
      HasDerivAt (fun u ↦ ‖x i ω u‖ ^ 2)
        (2 * ⟪x i ω s, (1 / (N₀ + k : ℝ)) • ∑ j ∈ Finset.Icc 1 (N₀ + k),
          ψ ‖x j ω s - x i ω s‖ • (x j ω s - x i ω s)⟫_ℝ) s := by
    intro i hi
    have hi' : i ∈ Finset.Icc 1 (population N₀ t s) := hpop ▸ hi
    have hxi := (hx ω).2.2.2 k s hs i hi'
    rw [hpop, Nat.cast_add] at hxi
    have hinner := HasDerivAt.inner ℝ hxi hxi
    simp only [real_inner_self_eq_norm_sq] at hinner
    rw [real_inner_comm _ (x i ω s), ← two_mul] at hinner
    rwa [real_inner_comm] at hinner
  have hsum : HasDerivAt (fun u ↦ ∑ i ∈ Finset.Icc 1 (N₀ + k), ‖x i ω u‖ ^ 2)
      (∑ i ∈ Finset.Icc 1 (N₀ + k),
        2 * ⟪x i ω s, (1 / (N₀ + k : ℝ)) • ∑ j ∈ Finset.Icc 1 (N₀ + k),
          ψ ‖x j ω s - x i ω s‖ • (x j ω s - x i ω s)⟫_ℝ) s :=
    HasDerivAt.fun_sum hterm
  set T : ℝ := ∑ i ∈ Finset.Icc 1 (N₀ + k), ∑ j ∈ Finset.Icc 1 (N₀ + k),
    ψ ‖x j ω s - x i ω s‖ * ⟪x i ω s, x j ω s - x i ω s⟫_ℝ
  have hT_symm : 2 * T =
      -(∑ i ∈ Finset.Icc 1 (N₀ + k), ∑ j ∈ Finset.Icc 1 (N₀ + k),
        ψ ‖x j ω s - x i ω s‖ * ‖x j ω s - x i ω s‖ ^ 2) := by
    have hT_swap : T = ∑ i ∈ Finset.Icc 1 (N₀ + k), ∑ j ∈ Finset.Icc 1 (N₀ + k),
        ψ ‖x j ω s - x i ω s‖ * (-⟪x j ω s, x j ω s - x i ω s⟫_ℝ) := by
      calc T
          = ∑ j ∈ Finset.Icc 1 (N₀ + k), ∑ i ∈ Finset.Icc 1 (N₀ + k),
              ψ ‖x j ω s - x i ω s‖ * ⟪x i ω s, x j ω s - x i ω s⟫_ℝ := Finset.sum_comm
        _ = ∑ i ∈ Finset.Icc 1 (N₀ + k), ∑ j ∈ Finset.Icc 1 (N₀ + k),
              ψ ‖x j ω s - x i ω s‖ * (-⟪x j ω s, x j ω s - x i ω s⟫_ℝ) := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            rw [norm_sub_rev, ← neg_sub (x j ω s) (x i ω s), inner_neg_right]
    calc 2 * T = T + T := two_mul T
      _ = ∑ i ∈ Finset.Icc 1 (N₀ + k), ∑ j ∈ Finset.Icc 1 (N₀ + k),
            ψ ‖x j ω s - x i ω s‖ *
              (⟪x i ω s, x j ω s - x i ω s⟫_ℝ + (-⟪x j ω s, x j ω s - x i ω s⟫_ℝ)) := by
          nth_rw 2 [hT_swap]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = -(∑ i ∈ Finset.Icc 1 (N₀ + k), ∑ j ∈ Finset.Icc 1 (N₀ + k),
            ψ ‖x j ω s - x i ω s‖ * ‖x j ω s - x i ω s‖ ^ 2) := by
          simp only [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          have hdiff : ⟪x i ω s, x j ω s - x i ω s⟫_ℝ + (-⟪x j ω s, x j ω s - x i ω s⟫_ℝ) =
              -(‖x j ω s - x i ω s‖ ^ 2) := by
            rw [← sub_eq_add_neg, ← inner_sub_left, ← neg_sub (x j ω s) (x i ω s),
              inner_neg_left, real_inner_self_eq_norm_sq]
          rw [hdiff]
          ring
  have hd := hsum.const_mul (1 / (N₀ + k : ℝ))
  have hval :
      (1 / (N₀ + k : ℝ)) *
        (∑ i ∈ Finset.Icc 1 (N₀ + k),
          2 * ⟪x i ω s, (1 / (N₀ + k : ℝ)) • ∑ j ∈ Finset.Icc 1 (N₀ + k),
            ψ ‖x j ω s - x i ω s‖ • (x j ω s - x i ω s)⟫_ℝ) =
      -(1 / ((N₀ + k : ℝ) ^ 2)) *
        ∑ i ∈ Finset.Icc 1 (N₀ + k), ∑ j ∈ Finset.Icc 1 (N₀ + k),
          ψ ‖x j ω s - x i ω s‖ * ‖x j ω s - x i ω s‖ ^ 2 := by
    have hinner_exp :
        (∑ i ∈ Finset.Icc 1 (N₀ + k),
          2 * ⟪x i ω s, (1 / (N₀ + k : ℝ)) • ∑ j ∈ Finset.Icc 1 (N₀ + k),
            ψ ‖x j ω s - x i ω s‖ • (x j ω s - x i ω s)⟫_ℝ) =
        (1 / (N₀ + k : ℝ)) * (2 * T) := by
      simp only [T, inner_smul_right, inner_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hinner_exp, hT_symm]
    field_simp [hNpos.ne']
  rwa [hval] at hd

/-- Energy dissipation law on interior intervals: $\dot{m}_2(s) = D(s)$ for
$s \in (t_k, t_{k+1})$ (Section 3.1, line 120). -/
theorem hasDerivAt_moment2 {N₀ : ℕ} (hN₀ : 1 ≤ N₀) {t : ℕ → ℝ} (ht : ODE.IsImpulsiveGrid t)
    {ψ : ℝ → ℝ} {x₀ : ℕ → EuclideanSpace ℝ (Fin d)} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {x : ℕ → Ω → ℝ → EuclideanSpace ℝ (Fin d)} (hx : IsClassicalSolution N₀ t ψ x₀ X x)
    (ω : Ω) (k : ℕ) {s : ℝ} (hs : s ∈ Set.Ioo (t k) (t (k + 1))) :
    HasDerivAt (moment2 N₀ t x ω) (dissipation N₀ t ψ x ω s) s := by
  rw [dissipation_eq_of_mem_Ico ht ⟨hs.1.le, hs.2⟩]
  refine (fixed_moment2_hasDerivAt hN₀ ht hx ω k hs).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hs] with u hu
  exact moment2_eq_of_mem_Ico ht ⟨hu.1.le, hu.2⟩

private lemma fixed_moment1_eq_const {N₀ : ℕ} {t : ℕ → ℝ} (ht : ODE.IsImpulsiveGrid t)
    {ψ : ℝ → ℝ} {x₀ : ℕ → EuclideanSpace ℝ (Fin d)} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {x : ℕ → Ω → ℝ → EuclideanSpace ℝ (Fin d)} (hx : IsClassicalSolution N₀ t ψ x₀ X x)
    (ω : Ω) (k : ℕ) {s : ℝ} (hs : s ∈ Set.Icc (t k) (t (k + 1))) :
    (1 / (N₀ + k : ℝ)) • ∑ j ∈ Finset.Icc 1 (N₀ + k), x j ω s =
      (1 / (N₀ + k : ℝ)) • ∑ j ∈ Finset.Icc 1 (N₀ + k), x j ω (t k) := by
  let f : ℝ → EuclideanSpace ℝ (Fin d) :=
    fun u ↦ (1 / (N₀ + k : ℝ)) • ∑ j ∈ Finset.Icc 1 (N₀ + k), x j ω u
  let mid : ℝ := (t k + t (k + 1)) / 2
  have hlt : t k < t (k + 1) := ht.lt_succ k
  have hmid : mid ∈ Set.Ioo (t k) (t (k + 1)) :=
    ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
  have hIoo_const : ∀ u ∈ Set.Ioo (t k) (t (k + 1)), f u = f mid := by
    intro u hu
    have hle := (convex_Ioo (t k) (t (k + 1))).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := f) (f' := fun _ ↦ (0 : EuclideanSpace ℝ (Fin d))) (C := 0)
      (fun w hw ↦ (fixed_moment1_hasDerivAt ht hx ω k hw).hasDerivWithinAt)
      (fun _ _ ↦ by simp) hmid hu
    simp only [zero_mul, norm_le_zero_iff, sub_eq_zero] at hle
    exact hle
  have hIcc_const : ∀ u ∈ Set.Icc (t k) (t (k + 1)), f u = f mid := by
    intro u hu
    have hu_clos : u ∈ closure (Set.Ioo (t k) (t (k + 1))) := by
      rw [closure_Ioo hlt.ne]
      exact hu
    have htend : Tendsto f (𝓝[Set.Ioo (t k) (t (k + 1))] u) (𝓝 (f u)) :=
      ((continuousOn_moment1 hx ω k) u hu).mono Set.Ioo_subset_Icc_self
    have hev : ∀ᶠ w in 𝓝[Set.Ioo (t k) (t (k + 1))] u, f w = f mid :=
      eventually_mem_nhdsWithin.mono hIoo_const
    have : (𝓝[Set.Ioo (t k) (t (k + 1))] u).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hu_clos
    exact tendsto_nhds_unique htend (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
  exact (hIcc_const s hs).trans (hIcc_const (t k) ⟨le_rfl, hlt.le⟩).symm

private lemma intervalIntegral_dissipation_eq_fixed {N₀ : ℕ} {t : ℕ → ℝ}
    (ht : ODE.IsImpulsiveGrid t) (ψ : ℝ → ℝ)
    (x : ℕ → Ω → ℝ → EuclideanSpace ℝ (Fin d))
    (ω : Ω) (k : ℕ) {a b : ℝ} (ha : a ∈ Set.Icc (t k) (t (k + 1)))
    (hb : b ∈ Set.Icc (t k) (t (k + 1))) :
    ∫ u in a..b, dissipation N₀ t ψ x ω u =
      ∫ u in a..b,
        -(1 / ((N₀ + k : ℝ) ^ 2)) *
          ∑ i ∈ Finset.Icc 1 (N₀ + k), ∑ j ∈ Finset.Icc 1 (N₀ + k),
            ψ ‖x j ω u - x i ω u‖ * ‖x j ω u - x i ω u‖ ^ 2 := by
  refine intervalIntegral.integral_congr_ae ?_
  have hae : ∀ᵐ u ∂volume, u ≠ t (k + 1) :=
    (Set.countable_singleton (t (k + 1))).ae_notMem volume
  filter_upwards [hae] with u hne hu
  have hu_Icc : u ∈ Set.Icc (t k) (t (k + 1)) :=
    Set.uIcc_subset_Icc ha hb (Set.uIoc_subset_uIcc hu)
  have hu_lt : u < t (k + 1) := lt_of_le_of_ne hu_Icc.2 hne
  exact dissipation_eq_of_mem_Ico ht ⟨hu_Icc.1, hu_lt⟩

private lemma fixed_moment2_sub_eq_integral_dissipation {N₀ : ℕ} (hN₀ : 1 ≤ N₀) {t : ℕ → ℝ}
    (ht : ODE.IsImpulsiveGrid t) {ψ : ℝ → ℝ} {ψ_min ψ_max : ℝ}
    (hψ : IsLipschitzBoundedWeight ψ ψ_min ψ_max)
    {x₀ : ℕ → EuclideanSpace ℝ (Fin d)} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {x : ℕ → Ω → ℝ → EuclideanSpace ℝ (Fin d)} (hx : IsClassicalSolution N₀ t ψ x₀ X x)
    (ω : Ω) (k : ℕ) {s : ℝ} (hs : s ∈ Set.Icc (t k) (t (k + 1))) :
    (1 / (N₀ + k : ℝ)) * ∑ j ∈ Finset.Icc 1 (N₀ + k), ‖x j ω s‖ ^ 2 -
        (1 / (N₀ + k : ℝ)) * ∑ j ∈ Finset.Icc 1 (N₀ + k), ‖x j ω (t k)‖ ^ 2 =
      ∫ u in (t k)..s, dissipation N₀ t ψ x ω u := by
  let f : ℝ → ℝ := fun u ↦ (1 / (N₀ + k : ℝ)) * ∑ j ∈ Finset.Icc 1 (N₀ + k), ‖x j ω u‖ ^ 2
  let f' : ℝ → ℝ := fun u ↦ -(1 / ((N₀ + k : ℝ) ^ 2)) *
    ∑ i ∈ Finset.Icc 1 (N₀ + k), ∑ j ∈ Finset.Icc 1 (N₀ + k),
      ψ ‖x j ω u - x i ω u‖ * ‖x j ω u - x i ω u‖ ^ 2
  have hsub : Set.Icc (t k) s ⊆ Set.Icc (t k) (t (k + 1)) := Set.Icc_subset_Icc_right hs.2
  have hint_f' : IntervalIntegrable f' volume (t k) s := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hs.1]
    exact (continuousOn_dissipation hψ hx ω k).mono hsub
  have hftc : (∫ u in (t k)..s, f' u) = f s - f (t k) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1
      ((continuousOn_moment2 hx ω k).mono hsub)
      (fun u hu ↦ fixed_moment2_hasDerivAt hN₀ ht hx ω k ⟨hu.1, hu.2.trans_le hs.2⟩)
      hint_f'
  rw [← hftc, ← intervalIntegral_dissipation_eq_fixed ht ψ x ω k ⟨le_rfl, (ht.lt_succ k).le⟩ hs]

/-! ### 2. Left Limits and Jump Formulas at Arrival Times -/

/-- Left-hand limit of $m_1$ at arrival time $t_k$ ($k \ge 1$):
$\lim_{s \to t_k^-} m_1(s) = m_1(t_{k-1})$ (Section 3.1, line 136). -/
theorem tendsto_moment1_nhdsLT {N₀ : ℕ} {t : ℕ → ℝ} (ht : ODE.IsImpulsiveGrid t)
    {ψ : ℝ → ℝ} {x₀ : ℕ → EuclideanSpace ℝ (Fin d)} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {x : ℕ → Ω → ℝ → EuclideanSpace ℝ (Fin d)} (hx : IsClassicalSolution N₀ t ψ x₀ X x)
    (ω : Ω) {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (moment1 N₀ t x ω) (𝓝[<] (t k)) (𝓝 (moment1 N₀ t x ω (t (k - 1)))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simp only [Nat.succ_sub_one]
  have hcont : ContinuousWithinAt
      (fun u ↦ (1 / (N₀ + m : ℝ)) • ∑ j ∈ Finset.Icc 1 (N₀ + m), x j ω u)
      (Set.Iio (t (m + 1))) (t (m + 1)) :=
    ((continuousOn_moment1 hx ω m).continuousWithinAt
      ⟨(ht.lt_succ m).le, le_rfl⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsLT (ht.lt_succ m))
  have heq_end :
      (1 / (N₀ + m : ℝ)) • ∑ j ∈ Finset.Icc 1 (N₀ + m), x j ω (t (m + 1)) =
        moment1 N₀ t x ω (t m) := by
    rw [fixed_moment1_eq_const ht hx ω m ⟨(ht.lt_succ m).le, le_rfl⟩,
      moment1_eq_of_mem_Ico ht ⟨le_rfl, ht.lt_succ m⟩]
  rw [← heq_end]
  refine hcont.tendsto.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (ht.lt_succ m)] with u hu
  exact (moment1_eq_of_mem_Ico ht ⟨hu.1.le, hu.2⟩).symm

/-- Jump formula for the first moment at arrival time $t_k$ ($k \ge 1$)
(`\eqref{eq:m_1_jump_formula}`, line 135):
$$m_1(t_k) - m_1(t_{k-1}) = \frac{1}{N_0 + k} X_k - \frac{1}{N_0 + k} m_1(t_{k-1}).$$ -/
theorem jump_moment1 {N₀ : ℕ} (hN₀ : 1 ≤ N₀) {t : ℕ → ℝ} (ht : ODE.IsImpulsiveGrid t)
    {ψ : ℝ → ℝ} {x₀ : ℕ → EuclideanSpace ℝ (Fin d)} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {x : ℕ → Ω → ℝ → EuclideanSpace ℝ (Fin d)} (hx : IsClassicalSolution N₀ t ψ x₀ X x)
    (ω : Ω) {k : ℕ} (hk : 1 ≤ k) :
    moment1 N₀ t x ω (t k) - moment1 N₀ t x ω (t (k - 1)) =
      (1 / (N₀ + k : ℝ)) • X k ω - (1 / (N₀ + k : ℝ)) • moment1 N₀ t x ω (t (k - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simp only [Nat.succ_sub_one]
  have hNpos : (0 : ℝ) < (N₀ + (m + 1 : ℕ) : ℝ) := by positivity
  have hNne : (N₀ + (m + 1 : ℕ) : ℝ) ≠ 0 := hNpos.ne'
  have harrival : x ((N₀ + m) + 1) ω (t (m + 1)) = X (m + 1) ω := by
    have h := (hx ω).2.1 (m + 1) (Nat.le_add_left 1 m)
    rw [population_grid ht (m + 1), ← Nat.add_assoc] at h
    exact h
  have hprev_sum :
      ∑ j ∈ Finset.Icc 1 (N₀ + m), x j ω (t (m + 1)) =
        (N₀ + m : ℝ) • moment1 N₀ t x ω (t m) := by
    have hconst := fixed_moment1_eq_const ht hx ω m ⟨(ht.lt_succ m).le, le_rfl⟩
    have hm1 := moment1_eq_of_mem_Ico (N₀ := N₀) (x := x) (ω := ω) ht ⟨le_rfl, ht.lt_succ m⟩
    have hm_pos : (0 : ℝ) < (N₀ + m : ℝ) := by positivity
    rw [← hm1] at hconst
    calc ∑ j ∈ Finset.Icc 1 (N₀ + m), x j ω (t (m + 1))
        = (N₀ + m : ℝ) • ((1 / (N₀ + m : ℝ)) •
            ∑ j ∈ Finset.Icc 1 (N₀ + m), x j ω (t (m + 1))) := by
          rw [smul_smul, mul_one_div_cancel hm_pos.ne', one_smul]
      _ = (N₀ + m : ℝ) • moment1 N₀ t x ω (t m) := by rw [hconst]
  have htk :
      moment1 N₀ t x ω (t (m + 1)) =
        (1 / (N₀ + (m + 1 : ℕ) : ℝ)) •
          ((N₀ + m : ℝ) • moment1 N₀ t x ω (t m) + X (m + 1) ω) := by
    rw [moment1_eq_of_mem_Ico ht ⟨le_rfl, ht.lt_succ (m + 1)⟩,
      show N₀ + (m + 1) = (N₀ + m) + 1 by omega,
      Finset.sum_Icc_succ_top (by omega), hprev_sum, harrival]
  rw [htk]
  set v : EuclideanSpace ℝ (Fin d) := moment1 N₀ t x ω (t m)
  calc (1 / (N₀ + (m + 1 : ℕ) : ℝ)) • ((N₀ + m : ℝ) • v + X (m + 1) ω) - v
      = ((1 / (N₀ + (m + 1 : ℕ) : ℝ)) * (N₀ + m : ℝ)) • v +
          (1 / (N₀ + (m + 1 : ℕ) : ℝ)) • X (m + 1) ω - v := by
        rw [smul_add, smul_smul]
    _ = ((1 / (N₀ + (m + 1 : ℕ) : ℝ)) * (N₀ + m : ℝ) - 1) • v +
          (1 / (N₀ + (m + 1 : ℕ) : ℝ)) • X (m + 1) ω := by
        rw [sub_smul, one_smul]
        abel
    _ = (1 / (N₀ + (m + 1 : ℕ) : ℝ)) • X (m + 1) ω -
          (1 / (N₀ + (m + 1 : ℕ) : ℝ)) • v := by
        have hcoeff :
            (1 / (N₀ + (m + 1 : ℕ) : ℝ)) * (N₀ + m : ℝ) - 1 =
              -(1 / (N₀ + (m + 1 : ℕ) : ℝ)) := by
          push_cast
          field_simp [hNne]
          ring
        rw [hcoeff, neg_smul, sub_eq_add_neg, add_comm]

/-- Left-hand limit of $m_2$ at arrival time $t_k$ ($k \ge 1$):
$\lim_{s \to t_k^-} m_2(s) = m_2(t_{k-1}) + \int_{t_{k-1}}^{t_k} D(u)\,du$
(Section 3.1, line 143). -/
theorem tendsto_moment2_nhdsLT {N₀ : ℕ} (hN₀ : 1 ≤ N₀) {t : ℕ → ℝ} (ht : ODE.IsImpulsiveGrid t)
    {ψ : ℝ → ℝ} {ψ_min ψ_max : ℝ} (hψ : IsLipschitzBoundedWeight ψ ψ_min ψ_max)
    {x₀ : ℕ → EuclideanSpace ℝ (Fin d)} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {x : ℕ → Ω → ℝ → EuclideanSpace ℝ (Fin d)} (hx : IsClassicalSolution N₀ t ψ x₀ X x)
    (ω : Ω) {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (moment2 N₀ t x ω) (𝓝[<] (t k))
      (𝓝 (moment2 N₀ t x ω (t (k - 1)) + ∫ u in (t (k - 1))..(t k), dissipation N₀ t ψ x ω u)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simp only [Nat.succ_sub_one]
  have hcont : ContinuousWithinAt
      (fun u ↦ (1 / (N₀ + m : ℝ)) * ∑ j ∈ Finset.Icc 1 (N₀ + m), ‖x j ω u‖ ^ 2)
      (Set.Iio (t (m + 1))) (t (m + 1)) :=
    ((continuousOn_moment2 hx ω m).continuousWithinAt
      ⟨(ht.lt_succ m).le, le_rfl⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsLT (ht.lt_succ m))
  have heq_end :
      (1 / (N₀ + m : ℝ)) * ∑ j ∈ Finset.Icc 1 (N₀ + m), ‖x j ω (t (m + 1))‖ ^ 2 =
        moment2 N₀ t x ω (t m) + ∫ u in (t m)..(t (m + 1)), dissipation N₀ t ψ x ω u := by
    have hftc := fixed_moment2_sub_eq_integral_dissipation hN₀ ht hψ hx ω m
      ⟨(ht.lt_succ m).le, le_rfl⟩
    rw [moment2_eq_of_mem_Ico ht ⟨le_rfl, ht.lt_succ m⟩]
    linarith
  rw [← heq_end]
  refine hcont.tendsto.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (ht.lt_succ m)] with u hu
  exact (moment2_eq_of_mem_Ico ht ⟨hu.1.le, hu.2⟩).symm

/-- Jump formula for the second moment at arrival time $t_k$ ($k \ge 1$)
(`\eqref{eq:m_2_jump_formula}`, line 141):
$$\Delta_j m_2(t_k) = \frac{1}{N_0 + k} \|X_k\|^2 - \frac{1}{N_0 + k} m_2(t_k^-).$$ -/
theorem jumpAt_moment2 {N₀ : ℕ} (hN₀ : 1 ≤ N₀) {t : ℕ → ℝ} (ht : ODE.IsImpulsiveGrid t)
    {ψ : ℝ → ℝ} {ψ_min ψ_max : ℝ} (hψ : IsLipschitzBoundedWeight ψ ψ_min ψ_max)
    {x₀ : ℕ → EuclideanSpace ℝ (Fin d)} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {x : ℕ → Ω → ℝ → EuclideanSpace ℝ (Fin d)} (hx : IsClassicalSolution N₀ t ψ x₀ X x)
    (ω : Ω) {k : ℕ} (hk : 1 ≤ k) :
    ODE.jumpAt (moment2 N₀ t x ω) (t k) =
      (1 / (N₀ + k : ℝ)) * ‖X k ω‖ ^ 2 -
        (1 / (N₀ + k : ℝ)) * ODE.leftLimAt (moment2 N₀ t x ω) (t k) := by
  have hlim : ODE.leftLimAt (moment2 N₀ t x ω) (t k) =
      moment2 N₀ t x ω (t (k - 1)) + ∫ u in (t (k - 1))..(t k), dissipation N₀ t ψ x ω u :=
    ODE.leftLimAt_eq_of_tendsto (tendsto_moment2_nhdsLT hN₀ ht hψ hx ω hk)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simp only [Nat.succ_sub_one] at hlim ⊢
  have hNpos : (0 : ℝ) < (N₀ + (m + 1 : ℕ) : ℝ) := by positivity
  have hNne : (N₀ + (m + 1 : ℕ) : ℝ) ≠ 0 := hNpos.ne'
  have hm_pos : (0 : ℝ) < (N₀ + m : ℝ) := by positivity
  have harrival : x ((N₀ + m) + 1) ω (t (m + 1)) = X (m + 1) ω := by
    have h := (hx ω).2.1 (m + 1) (Nat.le_add_left 1 m)
    rw [population_grid ht (m + 1), ← Nat.add_assoc] at h
    exact h
  have hftc := fixed_moment2_sub_eq_integral_dissipation hN₀ ht hψ hx ω m
    ⟨(ht.lt_succ m).le, le_rfl⟩
  rw [← moment2_eq_of_mem_Ico ht ⟨le_rfl, ht.lt_succ m⟩] at hftc
  have hprev_sum :
      ∑ j ∈ Finset.Icc 1 (N₀ + m), ‖x j ω (t (m + 1))‖ ^ 2 =
        (N₀ + m : ℝ) * ODE.leftLimAt (moment2 N₀ t x ω) (t (m + 1)) := by
    rw [hlim]
    have h1 : (1 / (N₀ + m : ℝ)) * ∑ j ∈ Finset.Icc 1 (N₀ + m), ‖x j ω (t (m + 1))‖ ^ 2 =
        moment2 N₀ t x ω (t m) + ∫ u in (t m)..(t (m + 1)), dissipation N₀ t ψ x ω u := by
      linarith
    calc ∑ j ∈ Finset.Icc 1 (N₀ + m), ‖x j ω (t (m + 1))‖ ^ 2
        = (N₀ + m : ℝ) * ((1 / (N₀ + m : ℝ)) *
            ∑ j ∈ Finset.Icc 1 (N₀ + m), ‖x j ω (t (m + 1))‖ ^ 2) := by
          rw [← mul_assoc, mul_one_div_cancel hm_pos.ne', one_mul]
      _ = (N₀ + m : ℝ) *
            (moment2 N₀ t x ω (t m) + ∫ u in (t m)..(t (m + 1)), dissipation N₀ t ψ x ω u) := by
          rw [h1]
  have htk :
      moment2 N₀ t x ω (t (m + 1)) =
        (1 / (N₀ + (m + 1 : ℕ) : ℝ)) *
          ((N₀ + m : ℝ) * ODE.leftLimAt (moment2 N₀ t x ω) (t (m + 1)) +
            ‖X (m + 1) ω‖ ^ 2) := by
    rw [moment2_eq_of_mem_Ico ht ⟨le_rfl, ht.lt_succ (m + 1)⟩,
      show N₀ + (m + 1) = (N₀ + m) + 1 by omega,
      Finset.sum_Icc_succ_top (by omega), hprev_sum, harrival]
  rw [ODE.jumpAt_def, htk]
  push_cast
  field_simp [hNne]
  ring

/-! ### 3. Proposition 1: Closed-Form Moment Identities -/

private lemma moment1_grid_eq_sum {N₀ : ℕ} (hN₀ : 1 ≤ N₀) {t : ℕ → ℝ} (ht : ODE.IsImpulsiveGrid t)
    {ψ : ℝ → ℝ} {x₀ : ℕ → EuclideanSpace ℝ (Fin d)} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {x : ℕ → Ω → ℝ → EuclideanSpace ℝ (Fin d)} (hx : IsClassicalSolution N₀ t ψ x₀ X x)
    (ω : Ω) (k : ℕ) :
    moment1 N₀ t x ω (t k) =
      (1 / (N₀ + k : ℝ)) • ((∑ j ∈ Finset.Icc 1 N₀, x₀ j) + ∑ j ∈ Finset.Icc 1 k, X j ω) := by
  induction k with
  | zero =>
    rw [moment1_eq_of_mem_Ico ht ⟨le_rfl, ht.lt_succ 0⟩]
    simp only [Nat.cast_zero, add_zero, Finset.Icc_eq_empty_of_lt Nat.one_pos,
      Finset.sum_empty]
    congr 1
    exact Finset.sum_congr rfl fun j hj ↦ (hx ω).1 j hj
  | succ k ih =>
    have hjump := jump_moment1 hN₀ ht hx ω (Nat.le_add_left 1 k)
    simp only [add_tsub_cancel_right] at hjump
    have hNpos : (0 : ℝ) < (N₀ + (k + 1 : ℕ) : ℝ) := by positivity
    have hNne : (N₀ + (k + 1 : ℕ) : ℝ) ≠ 0 := hNpos.ne'
    have hkpos : (0 : ℝ) < (N₀ + k : ℝ) := by positivity
    have hstep :
        moment1 N₀ t x ω (t (k + 1)) =
          (1 / (N₀ + (k + 1 : ℕ) : ℝ)) • X (k + 1) ω +
            ((N₀ + k : ℝ) / (N₀ + (k + 1 : ℕ) : ℝ)) • moment1 N₀ t x ω (t k) := by
      have hcoeff :
          (1 : ℝ) - 1 / (N₀ + (k + 1 : ℕ) : ℝ) =
            (N₀ + k : ℝ) / (N₀ + (k + 1 : ℕ) : ℝ) := by
        push_cast
        field_simp [hNne]
        ring
      calc moment1 N₀ t x ω (t (k + 1))
          = (moment1 N₀ t x ω (t (k + 1)) - moment1 N₀ t x ω (t k)) +
              moment1 N₀ t x ω (t k) := (sub_add_cancel _ _).symm
        _ = (1 / (N₀ + (k + 1 : ℕ) : ℝ)) • X (k + 1) ω +
              ((1 : ℝ) - 1 / (N₀ + (k + 1 : ℕ) : ℝ)) • moment1 N₀ t x ω (t k) := by
            rw [hjump, sub_smul, one_smul]
            abel
        _ = (1 / (N₀ + (k + 1 : ℕ) : ℝ)) • X (k + 1) ω +
              ((N₀ + k : ℝ) / (N₀ + (k + 1 : ℕ) : ℝ)) • moment1 N₀ t x ω (t k) := by
            rw [hcoeff]
    have hscale :
        ((N₀ + k : ℝ) / (N₀ + (k + 1 : ℕ) : ℝ)) * (1 / (N₀ + k : ℝ)) =
          1 / (N₀ + (k + 1 : ℕ) : ℝ) := by
      push_cast
      field_simp [hNne, hkpos.ne']
    rw [hstep, ih, smul_smul, hscale, ← smul_add,
      Finset.sum_Icc_succ_top (Nat.le_add_left 1 k)]
    congr 1
    abel

private lemma moment2_grid_eq_sum {N₀ : ℕ} (hN₀ : 1 ≤ N₀) {t : ℕ → ℝ} (ht : ODE.IsImpulsiveGrid t)
    {ψ : ℝ → ℝ} {ψ_min ψ_max : ℝ} (hψ : IsLipschitzBoundedWeight ψ ψ_min ψ_max)
    {x₀ : ℕ → EuclideanSpace ℝ (Fin d)} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {x : ℕ → Ω → ℝ → EuclideanSpace ℝ (Fin d)} (hx : IsClassicalSolution N₀ t ψ x₀ X x)
    (ω : Ω) (k : ℕ) :
    moment2 N₀ t x ω (t k) =
      (1 / (N₀ + k : ℝ)) *
          ((∑ j ∈ Finset.Icc 1 N₀, ‖x₀ j‖ ^ 2) + ∑ j ∈ Finset.Icc 1 k, ‖X j ω‖ ^ 2) +
        ∑ j ∈ Finset.range k,
          ((N₀ + j : ℝ) / (N₀ + k : ℝ)) * ∫ u in (t j)..(t (j + 1)), dissipation N₀ t ψ x ω u := by
  induction k with
  | zero =>
    rw [moment2_eq_of_mem_Ico ht ⟨le_rfl, ht.lt_succ 0⟩]
    simp only [Nat.cast_zero, add_zero, Finset.Icc_eq_empty_of_lt Nat.one_pos,
      Finset.sum_empty, Finset.range_zero]
    congr 1
    exact Finset.sum_congr rfl fun j hj ↦ by rw [(hx ω).1 j hj]
  | succ k ih =>
    have hjump := jumpAt_moment2 hN₀ ht hψ hx ω (Nat.le_add_left 1 k)
    have hlim := ODE.leftLimAt_eq_of_tendsto
      (tendsto_moment2_nhdsLT hN₀ ht hψ hx ω (Nat.le_add_left 1 k))
    simp only [add_tsub_cancel_right] at hjump hlim
    have hNpos : (0 : ℝ) < (N₀ + (k + 1 : ℕ) : ℝ) := by positivity
    have hNne : (N₀ + (k + 1 : ℕ) : ℝ) ≠ 0 := hNpos.ne'
    have hkpos : (0 : ℝ) < (N₀ + k : ℝ) := by positivity
    have hcoeff :
        (1 : ℝ) - 1 / (N₀ + (k + 1 : ℕ) : ℝ) =
          (N₀ + k : ℝ) / (N₀ + (k + 1 : ℕ) : ℝ) := by
      push_cast
      field_simp [hNne]
      ring
    have hstep :
        moment2 N₀ t x ω (t (k + 1)) =
          (1 / (N₀ + (k + 1 : ℕ) : ℝ)) * ‖X (k + 1) ω‖ ^ 2 +
            ((N₀ + k : ℝ) / (N₀ + (k + 1 : ℕ) : ℝ)) *
              (moment2 N₀ t x ω (t k) + ∫ u in (t k)..(t (k + 1)), dissipation N₀ t ψ x ω u) := by
      calc moment2 N₀ t x ω (t (k + 1))
          = ODE.leftLimAt (moment2 N₀ t x ω) (t (k + 1)) +
              ODE.jumpAt (moment2 N₀ t x ω) (t (k + 1)) :=
            (ODE.leftLimAt_add_jumpAt _ _).symm
        _ = (1 / (N₀ + (k + 1 : ℕ) : ℝ)) * ‖X (k + 1) ω‖ ^ 2 +
              ((1 : ℝ) - 1 / (N₀ + (k + 1 : ℕ) : ℝ)) *
                ODE.leftLimAt (moment2 N₀ t x ω) (t (k + 1)) := by
            rw [hjump]; ring
        _ = (1 / (N₀ + (k + 1 : ℕ) : ℝ)) * ‖X (k + 1) ω‖ ^ 2 +
              ((N₀ + k : ℝ) / (N₀ + (k + 1 : ℕ) : ℝ)) *
                (moment2 N₀ t x ω (t k) +
                  ∫ u in (t k)..(t (k + 1)), dissipation N₀ t ψ x ω u) := by
            rw [hcoeff, hlim]
    have hscale0 :
        ((N₀ + k : ℝ) / (N₀ + (k + 1 : ℕ) : ℝ)) * (1 / (N₀ + k : ℝ)) =
          1 / (N₀ + (k + 1 : ℕ) : ℝ) := by
      push_cast
      field_simp [hNne, hkpos.ne']
    rw [hstep, ih, Finset.sum_Icc_succ_top (Nat.le_add_left 1 k), Finset.sum_range_succ,
      mul_add, mul_add, ← mul_assoc, hscale0, Finset.mul_sum]
    have hsum_scale :
        (∑ j ∈ Finset.range k,
          ((N₀ + k : ℝ) / (N₀ + (k + 1 : ℕ) : ℝ)) *
            (((N₀ + j : ℝ) / (N₀ + k : ℝ)) *
              ∫ u in (t j)..(t (j + 1)), dissipation N₀ t ψ x ω u)) =
        ∑ j ∈ Finset.range k,
          ((N₀ + j : ℝ) / (N₀ + (k + 1 : ℕ) : ℝ)) *
            ∫ u in (t j)..(t (j + 1)), dissipation N₀ t ψ x ω u := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hscalej :
          ((N₀ + k : ℝ) / (N₀ + (k + 1 : ℕ) : ℝ)) * ((N₀ + j : ℝ) / (N₀ + k : ℝ)) =
            (N₀ + j : ℝ) / (N₀ + (k + 1 : ℕ) : ℝ) := by
        push_cast
        field_simp [hNne, hkpos.ne']
      rw [← mul_assoc, hscalej]
    rw [hsum_scale]
    ring

/-- Closed-form expression for $m_1(s)$ on $s \in [t_k, t_{k+1})$
(Proposition 1(ii), ). -/
theorem moment1_eq_of_mem_Ico_sum {N₀ : ℕ} (hN₀ : 1 ≤ N₀) {t : ℕ → ℝ} (ht : ODE.IsImpulsiveGrid t)
    {ψ : ℝ → ℝ} {x₀ : ℕ → EuclideanSpace ℝ (Fin d)} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {x : ℕ → Ω → ℝ → EuclideanSpace ℝ (Fin d)} (hx : IsClassicalSolution N₀ t ψ x₀ X x)
    (ω : Ω) {k : ℕ} {s : ℝ} (hs : s ∈ Set.Ico (t k) (t (k + 1))) :
    moment1 N₀ t x ω s =
      (1 / (N₀ + k : ℝ)) • ((∑ j ∈ Finset.Icc 1 N₀, x₀ j) + ∑ j ∈ Finset.Icc 1 k, X j ω) := by
  rw [moment1_eq_of_mem_Ico ht hs,
    fixed_moment1_eq_const ht hx ω k ⟨hs.1, hs.2.le⟩,
    ← moment1_eq_of_mem_Ico ht ⟨le_rfl, ht.lt_succ k⟩]
  exact moment1_grid_eq_sum hN₀ ht hx ω k

/-- Closed-form expression for $m_2(s)$ on $s \in [t_k, t_{k+1})$
(Proposition 1(iii), ). -/
theorem moment2_eq_of_mem_Ico_sum {N₀ : ℕ} (hN₀ : 1 ≤ N₀) {t : ℕ → ℝ} (ht : ODE.IsImpulsiveGrid t)
    {ψ : ℝ → ℝ} {ψ_min ψ_max : ℝ} (hψ : IsLipschitzBoundedWeight ψ ψ_min ψ_max)
    {x₀ : ℕ → EuclideanSpace ℝ (Fin d)} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {x : ℕ → Ω → ℝ → EuclideanSpace ℝ (Fin d)} (hx : IsClassicalSolution N₀ t ψ x₀ X x)
    (ω : Ω) {k : ℕ} {s : ℝ} (hs : s ∈ Set.Ico (t k) (t (k + 1))) :
    moment2 N₀ t x ω s =
      (1 / (N₀ + k : ℝ)) *
          ((∑ j ∈ Finset.Icc 1 N₀, ‖x₀ j‖ ^ 2) + ∑ j ∈ Finset.Icc 1 k, ‖X j ω‖ ^ 2) +
        (∑ j ∈ Finset.range k,
          ((N₀ + j : ℝ) / (N₀ + k : ℝ)) *
            ∫ u in (t j)..(t (j + 1)), dissipation N₀ t ψ x ω u) +
        ∫ u in (t k)..s, dissipation N₀ t ψ x ω u := by
  have hftc := fixed_moment2_sub_eq_integral_dissipation hN₀ ht hψ hx ω k ⟨hs.1, hs.2.le⟩
  rw [← moment2_eq_of_mem_Ico ht hs, ← moment2_eq_of_mem_Ico ht ⟨le_rfl, ht.lt_succ k⟩] at hftc
  have hgrid := moment2_grid_eq_sum hN₀ ht hψ hx ω k
  linarith

/-- **Proposition 1 (, Section 3.1, lines 125–128).**
For any classical solution of `\eqref{eq:main}`–`\eqref{eq:IC}` on an impulsive grid $\{t_k\}$,
for every $k \ge 0$ and $s \in [t_k, t_{k+1})$,
1. $m_0(s) = 1$,
2. $m_1(s) = \frac{1}{N_0 + k}\left(\sum_{j=1}^{N_0} x_j^0 + \sum_{j=1}^k X_j\right)$,
3. $m_2(s) = \frac{1}{N_0 + k}\left(\sum_{j=1}^{N_0} \|x_j^0\|^2 + \sum_{j=1}^k \|X_j\|^2\right)
   + \sum_{j=0}^{k-1} \frac{N_0 + j}{N_0 + k} \int_{t_j}^{t_{j+1}} D(u)\,du
   + \int_{t_k}^s D(u)\,du$. -/
theorem proposition_1 {N₀ : ℕ} (hN₀ : 1 ≤ N₀) {t : ℕ → ℝ} (ht : ODE.IsImpulsiveGrid t)
    {ψ : ℝ → ℝ} {ψ_min ψ_max : ℝ} (hψ : IsLipschitzBoundedWeight ψ ψ_min ψ_max)
    {x₀ : ℕ → EuclideanSpace ℝ (Fin d)} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {x : ℕ → Ω → ℝ → EuclideanSpace ℝ (Fin d)} (hx : IsClassicalSolution N₀ t ψ x₀ X x)
    (ω : Ω) {k : ℕ} {s : ℝ} (hs : s ∈ Set.Ico (t k) (t (k + 1))) :
    moment0 N₀ t s = 1 ∧
    moment1 N₀ t x ω s =
      (1 / (N₀ + k : ℝ)) • ((∑ j ∈ Finset.Icc 1 N₀, x₀ j) + ∑ j ∈ Finset.Icc 1 k, X j ω) ∧
    moment2 N₀ t x ω s =
      (1 / (N₀ + k : ℝ)) *
          ((∑ j ∈ Finset.Icc 1 N₀, ‖x₀ j‖ ^ 2) + ∑ j ∈ Finset.Icc 1 k, ‖X j ω‖ ^ 2) +
        (∑ j ∈ Finset.range k,
          ((N₀ + j : ℝ) / (N₀ + k : ℝ)) *
            ∫ u in (t j)..(t (j + 1)), dissipation N₀ t ψ x ω u) +
        ∫ u in (t k)..s, dissipation N₀ t ψ x ω u :=
  ⟨moment0_eq_one hN₀ t s,
   moment1_eq_of_mem_Ico_sum hN₀ ht hx ω hs,
   moment2_eq_of_mem_Ico_sum hN₀ ht hψ hx ω hs⟩

/-! ### 4. Corollary 1: Mean-Square Moments of the First Moment -/

section Corollary1

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private lemma integrable_sum_finset {ι : Type*} (s : Finset ι)
    {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have hfun : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_finset {ι : Type*} (s : Finset ι)
    {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∫ ω, ∑ i ∈ s, f i ω ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have hfun : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω; exact Finset.sum_insert ha
    rw [hfun, integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_sum_finset s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

private lemma integrable_norm_sub_sq_incoming {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {m : EuclideanSpace ℝ (Fin d)} {σ : ℝ} (hX : HasIIDIncomingOpinions P X m σ)
    {i : ℕ} (hi : 1 ≤ i) :
    Integrable (fun ω ↦ ‖X i ω - m‖ ^ 2) P := by
  have hi2 : MemLp (fun ω ↦ X i ω - m) 2 P := (hX.2.2.1 i hi).sub (memLp_const m)
  simpa using hi2.integrable_norm_rpow two_ne_zero (by norm_num)

private lemma integrable_inner_incoming_sub {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {m : EuclideanSpace ℝ (Fin d)} {σ : ℝ} (hX : HasIIDIncomingOpinions P X m σ)
    {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    Integrable (fun ω ↦ ⟪X i ω - m, X j ω - m⟫_ℝ) P := by
  have hmeas_inner : AEStronglyMeasurable (fun ω ↦ ⟪X i ω - m, X j ω - m⟫_ℝ) P :=
    (continuous_inner.measurable.comp
      (((hX.2.1 i hi).sub measurable_const).prodMk
        ((hX.2.1 j hj).sub measurable_const))).aestronglyMeasurable
  have hdom : Integrable (fun ω ↦ (‖X i ω - m‖ ^ 2 + ‖X j ω - m‖ ^ 2) / 2) P :=
    ((integrable_norm_sub_sq_incoming hX hi).add
      (integrable_norm_sub_sq_incoming hX hj)).div_const 2
  refine hdom.mono' hmeas_inner (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  have habs := abs_real_inner_le_norm (X i ω - m) (X j ω - m)
  nlinarith [sq_nonneg (‖X i ω - m‖ - ‖X j ω - m‖)]

private lemma integral_inner_incoming_sub_eq_zero {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {m : EuclideanSpace ℝ (Fin d)} {σ : ℝ} (hX : HasIIDIncomingOpinions P X m σ)
    {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hij : i ≠ j) :
    ∫ ω, ⟪X i ω - m, X j ω - m⟫_ℝ ∂P = 0 := by
  have hind_ij : IndepFun (X i) (X j) P := by
    have hidx : i - 1 ≠ j - 1 := by omega
    have h := hX.2.2.2.1.indepFun hidx
    rwa [Nat.sub_add_cancel hi, Nat.sub_add_cancel hj] at h
  have hint_coord : ∀ (k : ℕ) (hk : 1 ≤ k) (r : Fin d),
      Integrable (fun ω ↦ X k ω r - m r) P := by
    intro k hk r
    have heq : (fun ω ↦ X k ω r - m r) =
        fun ω ↦ innerSLFlip ℝ (EuclideanSpace.single r (1 : ℝ)) (X k ω) - m r := by
      ext ω; simp [EuclideanSpace.inner_single_right]
    rw [heq]
    exact ((innerSLFlip ℝ (EuclideanSpace.single r (1 : ℝ))).integrable_comp
      ((hX.2.2.1 k hk).integrable one_le_two)).sub (integrable_const _)
  have hcoord : ∀ r : Fin d,
      ∫ ω, (X i ω r - m r) * (X j ω r - m r) ∂P = 0 := by
    intro r
    have hmeas_r : Measurable (fun v : EuclideanSpace ℝ (Fin d) ↦ v r - m r) := by fun_prop
    have hind_r : IndepFun (fun ω ↦ X i ω r - m r) (fun ω ↦ X j ω r - m r) P :=
      hind_ij.comp hmeas_r hmeas_r
    rw [hind_r.integral_fun_mul_eq_mul_integral (hint_coord i hi r).aestronglyMeasurable
      (hint_coord j hj r).aestronglyMeasurable]
    have h0 : ∫ ω, (X i ω r - m r) ∂P = 0 := by
      have heq : (fun ω ↦ X i ω r - m r) =
          fun ω ↦ innerSLFlip ℝ (EuclideanSpace.single r (1 : ℝ)) (X i ω) - m r := by
        ext ω; simp [EuclideanSpace.inner_single_right]
      rw [heq, integral_sub ((innerSLFlip ℝ (EuclideanSpace.single r (1 : ℝ))).integrable_comp
          ((hX.2.2.1 i hi).integrable one_le_two)) (integrable_const _)]
      change (∫ ω, ⟪X i ω, EuclideanSpace.single r (1 : ℝ)⟫_ℝ ∂P) -
        ∫ _, m r ∂P = 0
      rw [integral_inner_left_eq hX hi (EuclideanSpace.single r (1 : ℝ)),
        integral_const, probReal_univ, one_smul]
      simp [EuclideanSpace.inner_single_right]
    rw [h0, zero_mul]
  have hinner_eq : (fun ω ↦ ⟪X i ω - m, X j ω - m⟫_ℝ) =
      fun ω ↦ ∑ r : Fin d, (X i ω r - m r) * (X j ω r - m r) := by
    ext ω
    simp [PiLp.inner_apply, mul_comm]
  rw [hinner_eq, integral_sum_finset]
  · simp [hcoord]
  · intro r _
    have hmeas_r : Measurable (fun v : EuclideanSpace ℝ (Fin d) ↦ v r - m r) := by fun_prop
    exact (hind_ij.comp hmeas_r hmeas_r).integrable_mul
      (hint_coord i hi r) (hint_coord j hj r)

private lemma integral_sum_incoming_sub_sq {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {m : EuclideanSpace ℝ (Fin d)} {σ : ℝ} (hX : HasIIDIncomingOpinions P X m σ) (k : ℕ) :
    ∫ ω, ‖∑ j ∈ Finset.Icc 1 k, (X j ω - m)‖ ^ 2 ∂P = (k : ℝ) * σ ^ 2 := by
  have hexpand : (fun ω ↦ ‖∑ j ∈ Finset.Icc 1 k, (X j ω - m)‖ ^ 2) =
      fun ω ↦ ∑ i ∈ Finset.Icc 1 k, ∑ j ∈ Finset.Icc 1 k, ⟪X i ω - m, X j ω - m⟫_ℝ := by
    ext ω
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ inner_sum _ _ _
  rw [hexpand, integral_sum_finset]
  · have hinner_sum : ∀ i ∈ Finset.Icc 1 k,
        (∫ ω, ∑ j ∈ Finset.Icc 1 k, ⟪X i ω - m, X j ω - m⟫_ℝ ∂P) = σ ^ 2 := by
      intro i hi
      rw [integral_sum_finset _ fun j hj ↦
        integrable_inner_incoming_sub hX (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hj).1]
      rw [Finset.sum_eq_single i]
      · simp_rw [real_inner_self_eq_norm_sq]
        exact integral_norm_sub_mean_sq_eq_sq hX (Finset.mem_Icc.mp hi).1
      · intro j hj hji
        exact integral_inner_incoming_sub_eq_zero hX (Finset.mem_Icc.mp hi).1
          (Finset.mem_Icc.mp hj).1 hji.symm
      · intro hnot; exact absurd hi hnot
    rw [Finset.sum_congr rfl hinner_sum, Finset.sum_const, nsmul_eq_mul, Nat.card_Icc,
      Nat.add_sub_cancel]
  · intro i hi
    exact integrable_sum_finset _ fun j hj ↦
      integrable_inner_incoming_sub hX (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hj).1

private lemma integral_norm_add_sum_incoming_sub_sq
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {m : EuclideanSpace ℝ (Fin d)} {σ : ℝ}
    (hX : HasIIDIncomingOpinions P X m σ) (v₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    ∫ ω, ‖v₀ + ∑ j ∈ Finset.Icc 1 k, (X j ω - m)‖ ^ 2 ∂P =
      ‖v₀‖ ^ 2 + (k : ℝ) * σ ^ 2 := by
  set S : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ ∑ j ∈ Finset.Icc 1 k, (X j ω - m)
  have hint_cross : ∫ ω, ⟪v₀, S ω⟫_ℝ ∂P = 0 := by
    have heq : (fun ω ↦ ⟪v₀, S ω⟫_ℝ) =
        fun ω ↦ ∑ j ∈ Finset.Icc 1 k, (innerSLFlip ℝ v₀ (X j ω) - ⟪m, v₀⟫_ℝ) := by
      ext ω
      simp only [S, inner_sum, inner_sub_right]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [real_inner_comm (X j ω) v₀, real_inner_comm m v₀]
      rfl
    rw [heq, integral_sum_finset]
    · refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hint_j : Integrable (X j) P := (hX.2.2.1 j hj1).integrable one_le_two
      rw [integral_sub ((innerSLFlip ℝ v₀).integrable_comp hint_j) (integrable_const _)]
      change (∫ ω, ⟪X j ω, v₀⟫_ℝ ∂P) - ∫ _, ⟪m, v₀⟫_ℝ ∂P = 0
      rw [integral_inner_left_eq hX hj1 v₀, integral_const, probReal_univ, one_smul, sub_self]
    · intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hint_j : Integrable (X j) P := (hX.2.2.1 j hj1).integrable one_le_two
      exact ((innerSLFlip ℝ v₀).integrable_comp hint_j).sub (integrable_const _)
  have hint_S2 : Integrable (fun ω ↦ ‖S ω‖ ^ 2) P := by
    have hexp : (fun ω ↦ ‖S ω‖ ^ 2) =
        fun ω ↦ ∑ i ∈ Finset.Icc 1 k, ∑ j ∈ Finset.Icc 1 k, ⟪X i ω - m, X j ω - m⟫_ℝ := by
      ext ω
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      exact Finset.sum_congr rfl fun i _ ↦ inner_sum _ _ _
    rw [hexp]
    exact integrable_sum_finset _ fun i hi ↦ integrable_sum_finset _ fun j hj ↦
      integrable_inner_incoming_sub hX (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hj).1
  have hint_cross_int : Integrable (fun ω ↦ 2 * ⟪v₀, S ω⟫_ℝ) P := by
    have heq : (fun ω ↦ 2 * ⟪v₀, S ω⟫_ℝ) =
        fun ω ↦ 2 * ∑ j ∈ Finset.Icc 1 k, (innerSLFlip ℝ v₀ (X j ω) - ⟪m, v₀⟫_ℝ) := by
      ext ω
      simp only [S, inner_sum, inner_sub_right]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [real_inner_comm (X j ω) v₀, real_inner_comm m v₀]
      rfl
    rw [heq]
    refine Integrable.const_mul (integrable_sum_finset _ fun j hj ↦ ?_) 2
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    exact ((innerSLFlip ℝ v₀).integrable_comp ((hX.2.2.1 j hj1).integrable one_le_two)).sub
      (integrable_const _)
  have hnorm_exp : (fun ω ↦ ‖v₀ + S ω‖ ^ 2) =
      fun ω ↦ ‖v₀‖ ^ 2 + 2 * ⟪v₀, S ω⟫_ℝ + ‖S ω‖ ^ 2 :=
    funext fun ω ↦ norm_add_sq_real v₀ (S ω)
  rw [hnorm_exp,
    integral_add (f := fun ω ↦ ‖v₀‖ ^ 2 + 2 * ⟪v₀, S ω⟫_ℝ)
      ((integrable_const _).add hint_cross_int) hint_S2,
    integral_add (f := fun _ : Ω ↦ ‖v₀‖ ^ 2) (integrable_const _) hint_cross_int,
    integral_const, probReal_univ, one_smul,
    show ∫ ω, 2 * ⟪v₀, S ω⟫_ℝ ∂P = 2 * ∫ ω, ⟪v₀, S ω⟫_ℝ ∂P from integral_const_mul 2 _,
    hint_cross, mul_zero, add_zero, integral_sum_incoming_sub_sq hX k]

/-- **Corollary 1(i) (Section 3.1, line 147).**
For $s \in [t_k, t_{k+1})$,
$$\mathbb{E}\!\left[\|m_1(s) - m\|^2\right]
  = \frac{\left\|\sum_{j=1}^{N_0} (x_j^0 - m)\right\|^2 + k \sigma^2}{(N_0 + k)^2}.$$ -/
theorem corollary_1_centered_sq {N₀ : ℕ} (hN₀ : 1 ≤ N₀) {t : ℕ → ℝ} (ht : ODE.IsImpulsiveGrid t)
    {ψ : ℝ → ℝ} {x₀ : ℕ → EuclideanSpace ℝ (Fin d)} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {x : ℕ → Ω → ℝ → EuclideanSpace ℝ (Fin d)} {m : EuclideanSpace ℝ (Fin d)} {σ : ℝ}
    (hx : IsClassicalSolution N₀ t ψ x₀ X x) (hX : HasIIDIncomingOpinions P X m σ)
    {k : ℕ} {s : ℝ} (hs : s ∈ Set.Ico (t k) (t (k + 1))) :
    ∫ ω, ‖moment1 N₀ t x ω s - m‖ ^ 2 ∂P =
      (‖∑ j ∈ Finset.Icc 1 N₀, (x₀ j - m)‖ ^ 2 + (k : ℝ) * σ ^ 2) / ((N₀ + k : ℝ) ^ 2) := by
  have hNpos : (0 : ℝ) < (N₀ + k : ℝ) := by positivity
  have hNne : (N₀ + k : ℝ) ≠ 0 := hNpos.ne'
  set A₀ : EuclideanSpace ℝ (Fin d) := ∑ j ∈ Finset.Icc 1 N₀, (x₀ j - m)
  have hm_sub : (fun ω ↦ ‖moment1 N₀ t x ω s - m‖ ^ 2) =
      fun ω ↦ (1 / ((N₀ + k : ℝ) ^ 2)) * ‖A₀ + ∑ j ∈ Finset.Icc 1 k, (X j ω - m)‖ ^ 2 := by
    ext ω
    rw [moment1_eq_of_mem_Ico_sum hN₀ ht hx ω hs]
    have hsmul_m : (N₀ + k : ℝ) • m =
        (∑ _j ∈ Finset.Icc 1 N₀, m) + ∑ _j ∈ Finset.Icc 1 k, m := by
      simp [Nat.card_Icc, add_smul, Nat.cast_smul_eq_nsmul]
    have hvec : (1 / (N₀ + k : ℝ)) •
        ((∑ j ∈ Finset.Icc 1 N₀, x₀ j) + ∑ j ∈ Finset.Icc 1 k, X j ω) - m =
        (1 / (N₀ + k : ℝ)) • (A₀ + ∑ j ∈ Finset.Icc 1 k, (X j ω - m)) := by
      calc (1 / (N₀ + k : ℝ)) •
            ((∑ j ∈ Finset.Icc 1 N₀, x₀ j) + ∑ j ∈ Finset.Icc 1 k, X j ω) - m
          = (1 / (N₀ + k : ℝ)) •
              (((∑ j ∈ Finset.Icc 1 N₀, x₀ j) + ∑ j ∈ Finset.Icc 1 k, X j ω) -
                (N₀ + k : ℝ) • m) := by
            rw [smul_sub, smul_smul, one_div_mul_cancel hNne, one_smul]
        _ = (1 / (N₀ + k : ℝ)) • (A₀ + ∑ j ∈ Finset.Icc 1 k, (X j ω - m)) := by
            rw [hsmul_m]
            congr 1
            simp only [A₀, Finset.sum_sub_distrib]
            abel
    rw [hvec, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hNpos),
      mul_pow, one_div_pow]
  rw [hm_sub, integral_const_mul, integral_norm_add_sum_incoming_sub_sq hX A₀ k]
  ring

/-- **Corollary 1(ii) (Section 3.1, line 147).**
For $s \in [t_k, t_{k+1})$,
$$\mathbb{E}\!\left[\|m_1(s)\|^2\right]
  = \frac{\left\|\sum_{j=1}^{N_0} x_j^0\right\|^2 + k \sigma^2
    + 2k \left\langle \sum_{j=1}^{N_0} x_j^0, m \right\rangle + k^2 \|m\|^2}{(N_0 + k)^2}.$$ -/
theorem corollary_1_norm_sq {N₀ : ℕ} (hN₀ : 1 ≤ N₀) {t : ℕ → ℝ} (ht : ODE.IsImpulsiveGrid t)
    {ψ : ℝ → ℝ} {x₀ : ℕ → EuclideanSpace ℝ (Fin d)} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {x : ℕ → Ω → ℝ → EuclideanSpace ℝ (Fin d)} {m : EuclideanSpace ℝ (Fin d)} {σ : ℝ}
    (hx : IsClassicalSolution N₀ t ψ x₀ X x) (hX : HasIIDIncomingOpinions P X m σ)
    {k : ℕ} {s : ℝ} (hs : s ∈ Set.Ico (t k) (t (k + 1))) :
    ∫ ω, ‖moment1 N₀ t x ω s‖ ^ 2 ∂P =
      (‖∑ j ∈ Finset.Icc 1 N₀, x₀ j‖ ^ 2 + (k : ℝ) * σ ^ 2 +
        2 * (k : ℝ) * ⟪∑ j ∈ Finset.Icc 1 N₀, x₀ j, m⟫_ℝ + (k : ℝ) ^ 2 * ‖m‖ ^ 2) /
        ((N₀ + k : ℝ) ^ 2) := by
  have hNpos : (0 : ℝ) < (N₀ + k : ℝ) := by positivity
  set B₀ : EuclideanSpace ℝ (Fin d) := ∑ j ∈ Finset.Icc 1 N₀, x₀ j
  set C₀ : EuclideanSpace ℝ (Fin d) := B₀ + (k : ℝ) • m
  have hm_norm : (fun ω ↦ ‖moment1 N₀ t x ω s‖ ^ 2) =
      fun ω ↦ (1 / ((N₀ + k : ℝ) ^ 2)) * ‖C₀ + ∑ j ∈ Finset.Icc 1 k, (X j ω - m)‖ ^ 2 := by
    ext ω
    rw [moment1_eq_of_mem_Ico_sum hN₀ ht hx ω hs]
    have hvec : (1 / (N₀ + k : ℝ)) • (B₀ + ∑ j ∈ Finset.Icc 1 k, X j ω) =
        (1 / (N₀ + k : ℝ)) • (C₀ + ∑ j ∈ Finset.Icc 1 k, (X j ω - m)) := by
      congr 1
      have hsum_m : ∑ j ∈ Finset.Icc 1 k, (X j ω - m) =
          (∑ j ∈ Finset.Icc 1 k, X j ω) - (k : ℝ) • m := by
        simp [Finset.sum_sub_distrib, Nat.card_Icc, Nat.cast_smul_eq_nsmul]
      rw [hsum_m]
      simp only [C₀]
      abel
    rw [hvec, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hNpos),
      mul_pow, one_div_pow]
  have hC0_sq : ‖C₀‖ ^ 2 = ‖B₀‖ ^ 2 + 2 * (k : ℝ) * ⟪B₀, m⟫_ℝ + (k : ℝ) ^ 2 * ‖m‖ ^ 2 := by
    rw [show C₀ = B₀ + (k : ℝ) • m from rfl, norm_add_sq_real, inner_smul_right,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg k)]
    ring
  rw [hm_norm, integral_const_mul, integral_norm_add_sum_incoming_sub_sq hX C₀ k, hC0_sq]
  ring

/-- **Corollary 1(iii) (Section 3.1, line 148).**
The first moment converges in mean square to $m$ as $s \to +\infty$:
$$\lim_{s \to +\infty} \mathbb{E}\!\left[\|m_1(s) - m\|^2\right] = 0.$$ -/
theorem tendsto_integral_moment1_sub_mean_sq_zero {N₀ : ℕ} (hN₀ : 1 ≤ N₀)
    {t : ℕ → ℝ} (ht : ODE.IsImpulsiveGrid t) {ψ : ℝ → ℝ}
    {x₀ : ℕ → EuclideanSpace ℝ (Fin d)} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {x : ℕ → Ω → ℝ → EuclideanSpace ℝ (Fin d)} {m : EuclideanSpace ℝ (Fin d)} {σ : ℝ}
    (hx : IsClassicalSolution N₀ t ψ x₀ X x) (hX : HasIIDIncomingOpinions P X m σ) :
    Tendsto (fun s : ℝ ↦ ∫ ω, ‖moment1 N₀ t x ω s - m‖ ^ 2 ∂P) atTop (𝓝 0) := by
  set A : ℝ := ‖∑ j ∈ Finset.Icc 1 N₀, (x₀ j - m)‖ ^ 2
  let bound : ℕ → ℝ := fun k ↦ (A + (k : ℝ) * σ ^ 2) / ((N₀ + k : ℝ) ^ 2)
  have hbound_zero : Tendsto bound atTop (𝓝 0) := by
    let upper : ℕ → ℝ := fun k ↦ A * (1 / (k : ℝ)) ^ 2 + σ ^ 2 * (1 / (k : ℝ))
    have hupper_zero : Tendsto upper atTop (𝓝 0) := by
      have hinv : Tendsto (fun k : ℕ ↦ 1 / (k : ℝ)) atTop (𝓝 0) :=
        tendsto_one_div_atTop_nhds_zero_nat
      have h1 : Tendsto (fun k : ℕ ↦ A * (1 / (k : ℝ)) ^ 2) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := A)).mul (hinv.pow 2)
      have h2 : Tendsto (fun k : ℕ ↦ σ ^ 2 * (1 / (k : ℝ))) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := σ ^ 2)).mul hinv
      simpa [upper] using h1.add h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_zero
      (Eventually.of_forall fun k ↦ by dsimp [bound]; positivity) ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hNk_ge : (k : ℝ) ≤ (N₀ + k : ℝ) := by linarith [show (0 : ℝ) ≤ (N₀ : ℝ) by positivity]
    have hnum_nn : 0 ≤ A + (k : ℝ) * σ ^ 2 := by positivity
    calc bound k = (A + (k : ℝ) * σ ^ 2) / ((N₀ + k : ℝ) ^ 2) := rfl
      _ ≤ (A + (k : ℝ) * σ ^ 2) / ((k : ℝ) ^ 2) :=
          div_le_div_of_nonneg_left hnum_nn (sq_pos_of_pos hk_pos)
            (sq_le_sq.mpr (by rw [abs_of_pos hk_pos, abs_of_pos (by positivity)]; exact hNk_ge))
      _ = upper k := by
          dsimp [upper]
          field_simp [hk_pos.ne']
  have hcomp : Tendsto (fun s : ℝ ↦ bound (ODE.stepIndex t s)) atTop (𝓝 0) :=
    hbound_zero.comp (ODE.tendsto_stepIndex_atTop ht)
  refine hcomp.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
  exact (corollary_1_centered_sq hN₀ ht hx hX (ODE.mem_Ico_stepIndex ht hs)).symm

end Corollary1

/-! ### 5. Pathwise Second-Moment Bound and $\mathbb{P}$-Integrability -/

section Integrability

/-- Pathwise upper bound on $m_2(s)$ by the initial and incoming kinetic energy (dropping
nonpositive dissipation integrals from Proposition 1(iii)). -/
theorem moment2_le_initial_plus_incoming {N₀ : ℕ} (hN₀ : 1 ≤ N₀) {t : ℕ → ℝ}
    (ht : ODE.IsImpulsiveGrid t) {ψ : ℝ → ℝ} {ψ_min ψ_max : ℝ}
    (hψ : IsLipschitzBoundedWeight ψ ψ_min ψ_max)
    {x₀ : ℕ → EuclideanSpace ℝ (Fin d)} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {x : ℕ → Ω → ℝ → EuclideanSpace ℝ (Fin d)} (hx : IsClassicalSolution N₀ t ψ x₀ X x)
    (ω : Ω) {k : ℕ} {s : ℝ} (hs : s ∈ Set.Ico (t k) (t (k + 1))) :
    moment2 N₀ t x ω s ≤
      (1 / (N₀ + k : ℝ)) *
        ((∑ j ∈ Finset.Icc 1 N₀, ‖x₀ j‖ ^ 2) + ∑ j ∈ Finset.Icc 1 k, ‖X j ω‖ ^ 2) := by
  have hψ_nn : ∀ r : ℝ, 0 ≤ r → 0 ≤ ψ r := fun r hr ↦ hψ.1.le.trans (hψ.2.1 r hr).1
  have h_int_nonpos : ∀ (j : ℕ) {b : ℝ}, b ∈ Set.Icc (t j) (t (j + 1)) →
      ∫ u in (t j)..b, dissipation N₀ t ψ x ω u ≤ 0 := by
    intro j b hb
    rw [intervalIntegral_dissipation_eq_fixed ht ψ x ω j ⟨le_rfl, (ht.lt_succ j).le⟩ hb]
    have hsub : Set.Icc (t j) b ⊆ Set.Icc (t j) (t (j + 1)) := Set.Icc_subset_Icc_right hb.2
    have hint_f : IntervalIntegrable
        (fun u ↦ -(1 / ((N₀ + j : ℝ) ^ 2)) *
          ∑ i ∈ Finset.Icc 1 (N₀ + j), ∑ r ∈ Finset.Icc 1 (N₀ + j),
            ψ ‖x r ω u - x i ω u‖ * ‖x r ω u - x i ω u‖ ^ 2) volume (t j) b := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hb.1]
      exact (continuousOn_dissipation hψ hx ω j).mono hsub
    calc ∫ u in (t j)..b,
          -(1 / ((N₀ + j : ℝ) ^ 2)) *
            ∑ i ∈ Finset.Icc 1 (N₀ + j), ∑ r ∈ Finset.Icc 1 (N₀ + j),
              ψ ‖x r ω u - x i ω u‖ * ‖x r ω u - x i ω u‖ ^ 2
        ≤ ∫ _u in (t j)..b, (0 : ℝ) := by
          refine intervalIntegral.integral_mono_on hb.1 hint_f intervalIntegrable_const fun u _ ↦ ?_
          have hsum_nn : 0 ≤ ∑ i ∈ Finset.Icc 1 (N₀ + j), ∑ r ∈ Finset.Icc 1 (N₀ + j),
              ψ ‖x r ω u - x i ω u‖ * ‖x r ω u - x i ω u‖ ^ 2 :=
            Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
              mul_nonneg (hψ_nn _ (norm_nonneg _)) (sq_nonneg _)
          have hpre : -(1 / ((N₀ + j : ℝ) ^ 2)) ≤ 0 :=
            neg_nonpos.mpr (one_div_nonneg.mpr (sq_nonneg _))
          nlinarith
      _ = 0 := by simp
  have hsum_nonpos :
      (∑ j ∈ Finset.range k,
        ((N₀ + j : ℝ) / (N₀ + k : ℝ)) *
          ∫ u in (t j)..(t (j + 1)), dissipation N₀ t ψ x ω u) ≤ 0 := by
    refine Finset.sum_nonpos fun j _ ↦ ?_
    refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
    exact h_int_nonpos j ⟨(ht.lt_succ j).le, le_rfl⟩
  have hint_nonpos : ∫ u in (t k)..s, dissipation N₀ t ψ x ω u ≤ 0 :=
    h_int_nonpos k ⟨hs.1, hs.2.le⟩
  rw [moment2_eq_of_mem_Ico_sum hN₀ ht hψ hx ω hs]
  linarith

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Measurability of $m_1(\cdot, s)$ for $s \ge 0$. -/
theorem measurable_moment1 {N₀ : ℕ} {t : ℕ → ℝ}
    {x : ℕ → Ω → ℝ → EuclideanSpace ℝ (Fin d)}
    (hx_meas : IsMeasurableOpinionProcess N₀ t x) {s : ℝ} (hs : 0 ≤ s) :
    Measurable (fun ω ↦ moment1 N₀ t x ω s) := by
  simp only [moment1_def]
  exact (Finset.measurable_sum _ fun j hj ↦ hx_meas s hs j hj).const_smul
    (1 / (population N₀ t s : ℝ))

/-- Measurability of $m_2(\cdot, s)$ for $s \ge 0$. -/
theorem measurable_moment2 {N₀ : ℕ} {t : ℕ → ℝ}
    {x : ℕ → Ω → ℝ → EuclideanSpace ℝ (Fin d)}
    (hx_meas : IsMeasurableOpinionProcess N₀ t x) {s : ℝ} (hs : 0 ≤ s) :
    Measurable (fun ω ↦ moment2 N₀ t x ω s) := by
  simp only [moment2_def]
  exact (Finset.measurable_sum _ fun j hj ↦ (hx_meas s hs j hj).norm.pow_const 2).const_mul _

/-- Measurability of $\mathcal{V}(\{x(\cdot, s)\})$ for $s \ge 0$. -/
theorem measurable_varianceFunctional {N₀ : ℕ} {t : ℕ → ℝ}
    {x : ℕ → Ω → ℝ → EuclideanSpace ℝ (Fin d)}
    (hx_meas : IsMeasurableOpinionProcess N₀ t x) {s : ℝ} (hs : 0 ≤ s) :
    Measurable (fun ω ↦ varianceFunctional N₀ t x ω s) := by
  have hm1 := measurable_moment1 hx_meas hs
  simp only [varianceFunctional_def]
  exact (Finset.measurable_sum _ fun j hj ↦
    ((hx_meas s hs j hj).sub hm1).norm.pow_const 2).const_mul _

/-- Measurability of the mean-square error functional for $s \ge 0$. -/
theorem measurable_meanSquareErrorToMean {N₀ : ℕ} {t : ℕ → ℝ}
    {x : ℕ → Ω → ℝ → EuclideanSpace ℝ (Fin d)}
    (hx_meas : IsMeasurableOpinionProcess N₀ t x) (m : EuclideanSpace ℝ (Fin d))
    {s : ℝ} (hs : 0 ≤ s) :
    Measurable (fun ω ↦ meanSquareErrorToMean N₀ t x m ω s) := by
  simp only [meanSquareErrorToMean_def]
  exact (Finset.measurable_sum _ fun j hj ↦
    ((hx_meas s hs j hj).sub measurable_const).norm.pow_const 2).const_mul _

/-- $\mathbb{P}$-integrability of $m_2(\cdot, s)$ for every $s \ge 0$. -/
theorem integrable_moment2 {N₀ : ℕ} (hN₀ : 1 ≤ N₀) {t : ℕ → ℝ} (ht : ODE.IsImpulsiveGrid t)
    {ψ : ℝ → ℝ} {ψ_min ψ_max : ℝ} (hψ : IsLipschitzBoundedWeight ψ ψ_min ψ_max)
    {x₀ : ℕ → EuclideanSpace ℝ (Fin d)} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {x : ℕ → Ω → ℝ → EuclideanSpace ℝ (Fin d)} {m : EuclideanSpace ℝ (Fin d)} {σ : ℝ}
    (hx : IsClassicalSolution N₀ t ψ x₀ X x) (hx_meas : IsMeasurableOpinionProcess N₀ t x)
    (hX : HasIIDIncomingOpinions P X m σ) {s : ℝ} (hs : 0 ≤ s) :
    Integrable (fun ω ↦ moment2 N₀ t x ω s) P := by
  set k : ℕ := ODE.stepIndex t s
  have hmem : s ∈ Set.Ico (t k) (t (k + 1)) := ODE.mem_Ico_stepIndex ht hs
  let dom : Ω → ℝ := fun ω ↦
    (1 / (N₀ + k : ℝ)) *
      ((∑ j ∈ Finset.Icc 1 N₀, ‖x₀ j‖ ^ 2) + ∑ j ∈ Finset.Icc 1 k, ‖X j ω‖ ^ 2)
  have hdom_int : Integrable dom P := by
    refine Integrable.const_mul ((integrable_const _).add (integrable_sum_finset _ fun j hj ↦ ?_)) _
    simpa using (hX.2.2.1 j (Finset.mem_Icc.mp hj).1).integrable_norm_rpow two_ne_zero (by norm_num)
  refine hdom_int.mono' (measurable_moment2 hx_meas hs).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (moment2_nonneg N₀ t x ω s)]
  exact moment2_le_initial_plus_incoming hN₀ ht hψ hx ω hmem

/-- $\mathbb{P}$-integrability of $\mathcal{V}(\{x(\cdot, s)\})$ for every $s \ge 0$. -/
theorem integrable_varianceFunctional {N₀ : ℕ} (hN₀ : 1 ≤ N₀) {t : ℕ → ℝ}
    (ht : ODE.IsImpulsiveGrid t) {ψ : ℝ → ℝ} {ψ_min ψ_max : ℝ}
    (hψ : IsLipschitzBoundedWeight ψ ψ_min ψ_max)
    {x₀ : ℕ → EuclideanSpace ℝ (Fin d)} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {x : ℕ → Ω → ℝ → EuclideanSpace ℝ (Fin d)} {m : EuclideanSpace ℝ (Fin d)} {σ : ℝ}
    (hx : IsClassicalSolution N₀ t ψ x₀ X x) (hx_meas : IsMeasurableOpinionProcess N₀ t x)
    (hX : HasIIDIncomingOpinions P X m σ) {s : ℝ} (hs : 0 ≤ s) :
    Integrable (fun ω ↦ varianceFunctional N₀ t x ω s) P := by
  refine (integrable_moment2 hN₀ ht hψ hx hx_meas hX hs).mono'
    (measurable_varianceFunctional hx_meas hs).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (varianceFunctional_nonneg N₀ t x ω s),
    varianceFunctional_eq_moment2_sub_norm_sq hN₀ t x ω s]
  linarith [sq_nonneg ‖moment1 N₀ t x ω s‖]

/-- $\mathbb{P}$-integrability of the empirical mean-square distance to $m$ for every $s \ge 0$. -/
theorem integrable_meanSquareErrorToMean {N₀ : ℕ} (hN₀ : 1 ≤ N₀) {t : ℕ → ℝ}
    (ht : ODE.IsImpulsiveGrid t) {ψ : ℝ → ℝ} {ψ_min ψ_max : ℝ}
    (hψ : IsLipschitzBoundedWeight ψ ψ_min ψ_max)
    {x₀ : ℕ → EuclideanSpace ℝ (Fin d)} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {x : ℕ → Ω → ℝ → EuclideanSpace ℝ (Fin d)} {m : EuclideanSpace ℝ (Fin d)} {σ : ℝ}
    (hx : IsClassicalSolution N₀ t ψ x₀ X x) (hx_meas : IsMeasurableOpinionProcess N₀ t x)
    (hX : HasIIDIncomingOpinions P X m σ) {s : ℝ} (hs : 0 ≤ s) :
    Integrable (fun ω ↦ meanSquareErrorToMean N₀ t x m ω s) P := by
  have hdom : Integrable (fun ω ↦ 2 * moment2 N₀ t x ω s + 2 * ‖m‖ ^ 2) P :=
    ((integrable_moment2 hN₀ ht hψ hx hx_meas hX hs).const_mul 2).add (integrable_const _)
  refine hdom.mono' (measurable_meanSquareErrorToMean hx_meas m hs).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (meanSquareErrorToMean_nonneg N₀ t x m ω s)]
  have hNpos : (0 : ℝ) < (population N₀ t s : ℝ) := Nat.cast_pos.mpr (population_pos hN₀ t s)
  have hcard : ((Finset.Icc 1 (population N₀ t s)).card : ℝ) = (population N₀ t s : ℝ) := by
    simp [Nat.card_Icc]
  have hsum :
      ∑ j ∈ Finset.Icc 1 (population N₀ t s), ‖x j ω s - m‖ ^ 2 ≤
        2 * (∑ j ∈ Finset.Icc 1 (population N₀ t s), ‖x j ω s‖ ^ 2) +
          (population N₀ t s : ℝ) * (2 * ‖m‖ ^ 2) := by
    calc ∑ j ∈ Finset.Icc 1 (population N₀ t s), ‖x j ω s - m‖ ^ 2
        ≤ ∑ j ∈ Finset.Icc 1 (population N₀ t s), (2 * ‖x j ω s‖ ^ 2 + 2 * ‖m‖ ^ 2) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have htri : ‖x j ω s - m‖ ≤ ‖x j ω s‖ + ‖m‖ := norm_sub_le _ _
          nlinarith [norm_nonneg (x j ω s), norm_nonneg m, norm_nonneg (x j ω s - m),
            sq_nonneg (‖x j ω s‖ - ‖m‖)]
      _ = 2 * (∑ j ∈ Finset.Icc 1 (population N₀ t s), ‖x j ω s‖ ^ 2) +
            (population N₀ t s : ℝ) * (2 * ‖m‖ ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hcard]
  rw [meanSquareErrorToMean_def, moment2_def]
  have hmul := mul_le_mul_of_nonneg_left hsum (one_div_nonneg.mpr hNpos.le)
  have hid :
      (1 / (population N₀ t s : ℝ)) *
          (2 * (∑ j ∈ Finset.Icc 1 (population N₀ t s), ‖x j ω s‖ ^ 2) +
            (population N₀ t s : ℝ) * (2 * ‖m‖ ^ 2)) =
        2 * ((1 / (population N₀ t s : ℝ)) *
          ∑ j ∈ Finset.Icc 1 (population N₀ t s), ‖x j ω s‖ ^ 2) + 2 * ‖m‖ ^ 2 := by
    field_simp [hNpos.ne']
  linarith

end Integrability

end IntervalCalculus

end Papers.arxiv_2311_11774
